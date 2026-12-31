import Formalizations.UniversalNull.ThreadAction
import Formalizations.UniversalNull.GridMotion
import Formalizations.UniversalNull.ThreadMap

/-! Lift the direct-limit action covariantly. The map on regular opens takes inverse images under the inverse permutation. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion Samples
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable (line : OrderChain_d pairs θ E A)
local_alias "endpoints" => line.2.2.2.1
local_alias "bond" => line.2.2.2.2.1
local_alias "joins" => line.2.2.2.2.2.1
local_alias "triples" => line.2.2.2.2.2.2
variable {Δ Γ Λ Φ Ψ Ξ Θ z₀ z₁ : M.Domain}
variable (high : ThreadLimit_d pairs θ E A X R)
    (up : OpenPart_d pairs X R K₀ V₀ z₀ X₀ R₀ Φ)
    (upper : ∀ i, M.mem i θ → ∀ D V, OrderAt_d M E i D V → BooleanStage_d pairs D V)
open Support
variable {g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃ : M.Domain}
variable (moves : ChainAut_d pairs θ E A F) (onX : ThreadMap_d pairs θ A A F X X h)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate ThreadMotion_d / threadMotion_m (θ A X R K₀ V₀ F g) in M using I₀ :=
  ⟪∃ h, threadMap_sat_l(θ,A,A,F,X,X,h) ∧ aut_sat_l(X,R,X,h) ∧ aut_sat_l(K₀,V₀,K₀,g) ∧
    ∀ p q x y, entry_sat_l(p,q,h) → entry_sat_l(x,y,g) → (p ∈ x ↔ q ∈ y)⟫

include line high up moves in
theoremₛ thread_motion : ∃ g, ThreadMotion_d pairs θ A X R K₀ V₀ F g := by
  obtain_dep ⟨h,act⟩ := make_thread_map Z line line high.1 high.1 moves.1
  have a := thread_automorphism Z line high moves act
  obtain_dep ⟨k,inv,rev⟩ := aut_inverse_l zf a
  obtain_dep ⟨g,lift⟩ := lift_motion Z high.2.2 up.1 inv
  exact ⟨g,h,act,a,auto_lift Z lift,fun _ _ _ _ pq xy =>
    (read_motion Z inv lift xy ((rev _ _).mpr pq)).symm⟩

include high up moves in
theoremₛ motion_unique (a : ThreadMotion_d pairs θ A X R K₀ V₀ F g)
    (d : ThreadMotion_d pairs θ A X R K₀ V₀ F l) : g = l := by
  obtain_dep ⟨h,act,ah,ag,read⟩ := a
  obtain_dep ⟨k,next,_,al,read'⟩ := d
  obtain rfl := thread_map_unique Z high.1 moves.1 act next
  have same x y v (xy : ent x y g) (xv : ent x v l) : y = v := by
    apply Z.1.eq_of_same_members
    intro q
    have test (hq : M.mem q X) : M.mem q y ↔ M.mem q v := by
      obtain_dep ⟨p,pq⟩ := ah.onto _ hq
      exact (read _ _ _ _ pq xy).symm.trans (read' _ _ _ _ pq xv)
    exact ⟨fun hy => (test ((((up.1.1 _).mp (ag.domain _ _ xy).2).1 _ hy).1)).mp hy,
      fun hv => (test ((((up.1.1 _).mp (al.domain _ _ xv).2).1 _ hv).1)).mpr hv⟩
  apply aut_same Z ag al
  intro x y
  constructor
  · intro xy
    obtain_dep ⟨v,xv⟩ := al.total _ (ag.domain _ _ xy).1
    exact (same _ _ _ xy xv).symm ▸ xv
  intro xy
  obtain_dep ⟨v,xv⟩ := ag.total _ (al.domain _ _ xy).1
  exact (same _ _ _ xv xy) ▸ xv

include onX in
theoremₛ equivariant_leg (hi : M.mem i θ) (fi : ent i f F)
    (leg : ThreadLeg_d pairs θ E A X i I) : Equivariant_d M I f h := by
  intro p q x y pq px qy
  obtain_dep ⟨_,_,_,ff⟩ := leg.1
  obtain_dep ⟨v,_,xv⟩ := onX.1.2.2 _ (ff.output_mem_of_pairMember px)
  have tv := onX.2 _ hi _ _ _ _ _ fi pq xv ((leg.2 _ _).mp px).2
  exact thread_unique Z tv ((leg.2 _ _).mp qy).2 ▸ xv

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
