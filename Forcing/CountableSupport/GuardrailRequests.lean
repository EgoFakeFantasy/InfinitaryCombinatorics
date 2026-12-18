import GuardrailDirected

/-! Finite collections of limit requests and their simultaneous hits. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
section
variable (M : Structure.{u})

/-- A mark persists under strengthening. L records the limits
already met and T records hits at the individual indices. -/
set_predicate Persistent_d / persistent_m (D V L) in M :=
  ⟪∀ p ∈ D, ∀ q ∈ D, entry_sat_l(q,p,V) →
    ∀ a, entry_sat_l(a,p,L) → entry_sat_l(a,q,L)⟫

set_predicate Round_d / round_m (w T A n q) in M :=
  ⟪∃ k ∈ w, n ∈ k ∧ ∀ y ∈ A, Bounding.mark_sat_l(T,y,k,q)⟫

private set_predicate Decide_d / decide_m (w D V T A n p q) in M :=
  ⟪¬ cmp_sat_l(D,V,D,p,q) ∨ Round_d(w,T,A,n,q)⟫
end

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Requests_d / requests_m (w D V X L T) in M using I₀ :=
  ⟪Persistent_d(D,V,L) ∧ Persistent_d(D,V,T) ∧
    ∀ A, A ⊆ X → finite_sat_l(w,A) → ∀ p ∈ D, (∀ y ∈ A, entry_sat_l(y,p,L)) →
      ∀ n ∈ w, ∃ q ∈ D, entry_sat_l(q,p,V) ∧ Round_d(w,T,A,n,q)⟫

theoremₛ meet_round (O : order D V D) (gen : Generic_d M D V D Ω)
    (req : Requests_d pairs w D V X L T) (ax : M.MemberSubset A X) (fa : fin w A)
    (gp : Ω p) (active : ∀ y, M.mem y A → ent y p L) (hn : M.mem n w) :
    ∃ q, Ω q ∧ Round_d M w T A n q := by
  let ρ := (((((((Definable.nilEnv w).push w).push D).push V).push T).push A).push n).push p
  let φ : UnarySchema 7 := {
    code := closedₛ decide_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel q : φ.denote ρ q ↔ Decide_d M w D V T A n p q :=
    readₛ decide_sat_l M Z.1 (ρ.push q) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q,gq,test⟩ := Mathias.meet Z gen φ ρ (by
    intro s hs
    by_cases c : cmp D V D p s
    · obtain_dep ⟨r,hr,rs⟩ := c
      obtain_dep ⟨q,hq,qr,hit⟩ := req.2.2 A ax fa r hr.1
        (fun y hy => req.1 p (gen.proper p gp).1 r hr.1 hr.2.2 y (active y hy)) n hn
      exact ⟨q,hq,O.trans q r s hq hr.1 hs qr rs,(rel q).mpr (Or.inr hit)⟩
    exact ⟨s,hs,O.refl s hs,(rel s).mpr (Or.inl c)⟩)
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
  exact ⟨q,gq,((rel q).mp test).resolve_left
    (fun no => no ⟨r,⟨(gen.proper r gr).1,(gen.proper r gr).2,rp⟩,rq⟩)⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
