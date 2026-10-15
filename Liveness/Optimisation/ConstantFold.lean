import Liveness.Optimisation.Compact

namespace Liveness

def foldExpr : Expr → Expr
  | .const n => .const n
  | .var x => .var x
  | .add e₁ e₂ =>
    match foldExpr e₁, foldExpr e₂ with
    | .const n₁, .const n₂ => .const (n₁ + n₂)
    | e₁', e₂' => .add e₁' e₂'
  | .sub e₁ e₂ =>
    match foldExpr e₁, foldExpr e₂ with
    | .const n₁, .const n₂ => .const (n₁ - n₂)
    | e₁', e₂' => .sub e₁' e₂'
  | .mul e₁ e₂ =>
    match foldExpr e₁, foldExpr e₂ with
    | .const n₁, .const n₂ => .const (n₁ * n₂)
    | e₁', e₂' => .mul e₁' e₂'
  | .lt e₁ e₂ =>
    match foldExpr e₁, foldExpr e₂ with
    | .const n₁, .const n₂ => .const (if n₁ < n₂ then 1 else 0)
    | e₁', e₂' => .lt e₁' e₂'
  | .eq e₁ e₂ =>
    match foldExpr e₁, foldExpr e₂ with
    | .const n₁, .const n₂ => .const (if n₁ = n₂ then 1 else 0)
    | e₁', e₂' => .eq e₁' e₂'

theorem eval_foldExpr (e : Expr) (σ : State) : eval σ (foldExpr e) = eval σ e := by
  induction e with
  | const n => rfl
  | var x => rfl
  | add e₁ e₂ ih₁ ih₂ | sub e₁ e₂ ih₁ ih₂ | mul e₁ e₂ ih₁ ih₂
  | lt e₁ e₂ ih₁ ih₂ | eq e₁ e₂ ih₁ ih₂ =>
    simp only [foldExpr]
    split <;> simp_all [eval]

def foldIte : Expr → Stmt → Stmt → Stmt
  | .const n, s₁, s₂ => if n = 0 then s₂ else s₁
  | e, s₁, s₂ => .ite e s₁ s₂

def foldWhile : Expr → Stmt → Stmt
  | .const n, s => if n = 0 then .skip else .while (.const n) s
  | e, s => .while e s

def foldConstants : Stmt → Stmt
  | .skip => .skip
  | .assign x e => .assign x (foldExpr e)
  | .seq s₁ s₂ => .seq (foldConstants s₁) (foldConstants s₂)
  | .ite e s₁ s₂ => foldIte (foldExpr e) (foldConstants s₁) (foldConstants s₂)
  | .while e s => foldWhile (foldExpr e) (foldConstants s)

theorem bigStep_foldIte_iff (e : Expr) (s₁ s₂ : Stmt) (σ σ' : State) :
    BigStep (foldIte e s₁ s₂) σ σ' ↔ BigStep (.ite e s₁ s₂) σ σ' := by
  cases e with
  | const n =>
    by_cases hn : n = 0 <;> simp [foldIte, hn, bigStep_ite_iff, eval]
  | _ => rfl

theorem bigStep_foldWhile_iff (e : Expr) (s : Stmt) (σ σ' : State) :
    BigStep (foldWhile e s) σ σ' ↔ BigStep (.while e s) σ σ' := by
  cases e with
  | const n =>
    by_cases hn : n = 0
    · subst hn
      simp only [foldWhile]
      constructor
      · intro h
        cases h
        exact BigStep.whileFalse rfl
      · intro h
        cases h with
        | whileFalse => exact BigStep.skip _
        | whileTrue he => exact absurd rfl he
    · simp [foldWhile, hn]
  | _ => rfl

private theorem bigStep_while_map {e f : Expr} {s t : Stmt}
    (he : ∀ σ, eval σ e = eval σ f)
    (hb : ∀ σ σ', BigStep s σ σ' → BigStep t σ σ')
    {u : Stmt} {σ σ' : State} (h : BigStep u σ σ') (hu : u = .while e s) :
    BigStep (.while f t) σ σ' := by
  induction h with
  | whileFalse hguard =>
    cases hu
    exact BigStep.whileFalse (by rwa [← he])
  | whileTrue hguard hbody _ _ ihw =>
    cases hu
    exact BigStep.whileTrue (by rwa [← he]) (hb _ _ hbody) (ihw rfl)
  | _ => cases hu

theorem foldConstants_bigStep_iff (s : Stmt) (σ σ' : State) :
    BigStep (foldConstants s) σ σ' ↔ BigStep s σ σ' := by
  induction s generalizing σ σ' with
  | skip => rfl
  | assign x e =>
    constructor
    · intro h
      cases h
      rw [eval_foldExpr]
      exact BigStep.assign _ _ _
    · intro h
      cases h
      simpa only [foldConstants, eval_foldExpr] using BigStep.assign x (foldExpr e) σ
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [foldConstants, bigStep_seq_iff, ih₁, ih₂]
  | ite e s₁ s₂ ih₁ ih₂ =>
    simp only [foldConstants, bigStep_foldIte_iff, bigStep_ite_iff, eval_foldExpr, ih₁, ih₂]
  | «while» e s ih =>
    rw [foldConstants, bigStep_foldWhile_iff]
    exact ⟨fun h => bigStep_while_map (eval_foldExpr e) (fun σ σ' => (ih σ σ').1) h rfl,
      fun h => bigStep_while_map (fun σ => (eval_foldExpr e σ).symm)
        (fun σ σ' => (ih σ σ').2) h rfl⟩

theorem foldConstants_terminates_iff (s : Stmt) (σ σ' : State) :
    Terminates (foldConstants s) σ σ' ↔ Terminates s σ σ' := by
  rw [← bigStep_iff_terminates, ← bigStep_iff_terminates]
  exact foldConstants_bigStep_iff s σ σ'

theorem foldConstants_correct (s : Stmt) (L : VarSet) : ObsEquiv L s (foldConstants s) :=
  fun σ =>
    ⟨fun σ₁ h => ⟨σ₁, (foldConstants_terminates_iff s σ σ₁).2 h, Agree.refl L σ₁⟩,
      fun σ₂ h => ⟨σ₂, (foldConstants_terminates_iff s σ σ₂).1 h, Agree.refl L σ₂⟩⟩

theorem foldConstants_preserves_divergence (s : Stmt) (σ : State) :
    Diverges (s, σ) ↔ Diverges (foldConstants s, σ) :=
  (foldConstants_correct s []).diverges_iff σ

end Liveness
