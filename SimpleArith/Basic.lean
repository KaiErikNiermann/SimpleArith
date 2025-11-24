import Std.Tactic
import Mathlib.Logic.Relation

inductive BinOp where
  | add
  | sub
  | mul
  | div

inductive Expr where
  | const : Nat -> Expr
  | binop : BinOp -> Expr -> Expr -> Expr

def eval_op : BinOp → (Nat → Nat → Nat)
  | .add => Nat.add
  | .sub => Nat.sub
  | .mul => Nat.mul
  | .div => Nat.div

@[simp]
def eval : Expr -> Nat
  | Expr.const n => n
  | Expr.binop op e₁ e₂ =>
      let v₁ := eval e₁
      let v₂ := eval e₂
      eval_op op v₁ v₂

declare_syntax_cat arithTm

-- atoms
syntax num                      : arithTm
syntax "(" arithTm ")"          : arithTm

-- multiplicative level (higher precedence)
syntax:70 arithTm:70 "*" arithTm:71 : arithTm
syntax:70 arithTm:70 "/" arithTm:71 : arithTm

-- additive level (lower precedence)
syntax:60 arithTm:60 "+" arithTm:61 : arithTm
syntax:60 arithTm:60 "-" arithTm:61 : arithTm

syntax "ex{" arithTm "}" : term

macro_rules
  -- numerals
  | `(ex{ $n:num }) =>
      `(Expr.const $n)

  -- parentheses
  | `(ex{ ($t:arithTm) }) =>
      `(ex{$t})

  -- addition
  | `(ex{ $e₁:arithTm + $e₂:arithTm }) =>
      `(Expr.binop BinOp.add (ex{$e₁}) (ex{$e₂}))

  -- subtraction
  | `(ex{ $e₁:arithTm - $e₂:arithTm }) =>
      `(Expr.binop BinOp.sub (ex{$e₁}) (ex{$e₂}))

  -- multiplication
  | `(ex{ $e₁:arithTm * $e₂:arithTm }) =>
      `(Expr.binop BinOp.mul (ex{$e₁}) (ex{$e₂}))

  -- division
  | `(ex{ $e₁:arithTm / $e₂:arithTm }) =>
      `(Expr.binop BinOp.div (ex{$e₁}) (ex{$e₂}))

inductive Step : Expr -> Expr -> Prop
  | ST_BinOp1 {op : BinOp}
      {e₁ e₁' e₂ : Expr}
      (h : Step e₁ e₁') :
      Step (Expr.binop op e₁ e₂) (Expr.binop op e₁' e₂)
  | ST_BinOp2 {op : BinOp}
      {v₁ : Nat} {e₂ e₂' : Expr}
      (h : Step e₂ e₂') :
      Step (Expr.binop op (Expr.const v₁) e₂) (Expr.binop op (Expr.const v₁) e₂')
  | ST_BinOpConst (op : BinOp) (v₁ v₂ : Nat) :
      Step (Expr.binop op (Expr.const v₁) (Expr.const v₂))
           (Expr.const (eval_op op v₁ v₂))

open Relation

notation:50 rhs " [ " op " ] " lhs =>  Expr.binop op rhs lhs

abbrev MultiStep := Relation.ReflTransGen Step

notation:50 e " ->ⁿ " e' =>  Relation.ReflTransGen Step e e'

private lemma rw_lhs {lhs lhs' rhs op} (lhs_rw : lhs ->ⁿ lhs') :
    (lhs [op] rhs) ->ⁿ (lhs' [op] rhs) :=
  match lhs_rw with
  | .refl       => .refl
  | .tail S₁ S₂ => (rw_lhs S₁).tail (.ST_BinOp1 S₂)

private lemma rw_rhs {rhs rhs' lhs op} (rhs_rw : rhs ->ⁿ rhs') :
    ((.const lhs) [op] rhs) ->ⁿ ((.const lhs) [op] rhs') :=
  match rhs_rw with
  | .refl       => .refl
  | .tail S₁ S₂ => (rw_rhs S₁).tail (.ST_BinOp2 S₂)

private lemma rw_rhs' {rhs rhs' lhs op} (rhs_rw : rhs ->ⁿ rhs') :
    ((.const lhs) [op] rhs) ->ⁿ ((.const lhs) [op] rhs') :=
  .rec
    (refl := .refl)
    (tail := by
      intro _ _ _ hcb ih
      exact ih.tail (.ST_BinOp2 hcb)
    ) rhs_rw

private lemma rw_rhs'' {rhs rhs' lhs op} (rhs_rw : rhs ->ⁿ rhs') :
    ((.const lhs) [op] rhs) ->ⁿ ((.const lhs) [op] rhs') :=
  .head_induction_on
    (refl := .refl)
    (head := by
      intro _ _ hac _ ih
      exact ih.head (.ST_BinOp2 hac)
    ) rhs_rw

private lemma rw_const (op : BinOp) (lhs rhs : Nat) :
  ((.const lhs) [op] (.const rhs)) ->ⁿ .const (eval_op op lhs rhs) :=
  .single (.ST_BinOpConst op lhs rhs)

example : -- ((2 * 3) + 4) ->ⁿ 10
  ex{ ((2 * 3) + 4) } ->ⁿ ex{ 10 } :=
    (rw_lhs (rw_const .mul 2 3)).trans (rw_const .add 6 4)

theorem eval_correct (e : Expr) :
  ∃ v : Nat, (eval e = v) ∧ (e ->ⁿ (.const v)) := by
  induction e with
  | const n => exists n
  | binop op lhs rhs eval_lhs eval_rhs =>
    rcases eval_lhs with ⟨lhs_v, ⟨rhs_is_v, lhs_rw⟩⟩
    rcases eval_rhs with ⟨rhs_v, ⟨lhs_is_v, rhs_rw⟩⟩
    simp [rhs_is_v, lhs_is_v]

    exact
      (rw_lhs lhs_rw).trans (
        (rw_rhs rhs_rw).trans (
          rw_const op lhs_v rhs_v
        )
      )
