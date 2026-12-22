import Formalizations.UniversalNull.TreeTransfer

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
open RandomInput Prefix
variable (random : Full_d pairs w P D V)
    {M' : Structure.{u}} (Z' : M'.Models ZFC) (ι : M.Domain → M'.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, M'.mem y (ι x) ↔ ∃ t, M.mem t x ∧ ι t = y)
    (nat : M'.IsOmega (ι w)) {P' x' r' : M'.Domain} (py' : M'.IsPowerSetOf P' (ι w))
local_alias "tar" => kpair_interpretation_l M' Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "mem" => image_member_l ι inj all
local_alias "traceAt" => fun K => InTree_d M' (ι w) (ι K) x'

/-- A point in a larger model avoids the intersection of every old family
of open sets having arbitrarily small members. -/
def EscapesTests (w P : M.Domain) (x' : M'.Domain) :=
  ∀ H, (∀ i, M.mem i w → ∃ U, M.mem U H ∧ Error_d pairs w P i U) →
    ∃ U, M.mem U H ∧ ¬ ∃ n, M'.mem n (ι w) ∧ Inside_d M' (ι P) (ι U) n x'

variable (M : Structure.{u}) in
set_predicate UniformMiss_d / uniformMiss_m (w x L) in M :=
  ⟪∃ n ∈ w, ∀ K ∈ L, ∀ y ∈ K, ¬ CantorMass.agree_sat_l(n,x,y)⟫

include hw in
theoremₛ uniform_miss (fl : fin L) (outside : ∀ K, M.mem K L → ¬ InTree_d M w K x) :
    UniformMiss_d M w x L := by
  obtainₛ Q,pq := ⟪𝒫(L)⟫
  obtainₛ H,cut := ⟪I ∈ Q | uniformMiss_sat_l(w,x,I)⟫
  apply Forest.finite_requirements Z hw fl pq cut
  · intro I empty
    obtain_dep ⟨n,_,hn⟩ := hw.1.1
    exact ⟨n,hn,fun _ h => (empty _ h).elim⟩
  rintro I T J _ tl ⟨n,hn,no⟩ ins
  have away : ∃ m, M.mem m w ∧ ∀ y, M.mem y T → ¬ Agree_d M m x y := by
    apply Classical.byContradiction
    intro fail
    exact outside _ tl (fun m hm => Classical.byContradiction fun e =>
      fail ⟨m,hm,fun y h eq => e ⟨y,h,eq⟩⟩)
  obtain_dep ⟨m,hm,miss⟩ := away
  obtain_dep ⟨k,hk,nk,mk⟩ := join_nat Z hw hn hm
  refine ⟨k,hk,?_⟩
  intro U hu y hy eq
  rcases (ins U).mp hu with h|rfl
  · exact no _ h _ hy (trim nk eq)
  exact miss _ hy (trim mk eq)

include hw py random Z' inj all nat in
theoremₛ escapes_dense (safe : EscapesTests Z ι w P x')
    (dense : ∀ s, M.mem s D → ∃ t, Below_d M D V D t s ∧ M.mem t I)
    (down : ∀ s, M.mem s I → ∀ t, Below_d M D V D t s → M.mem t I) :
    ∃ K, M.mem K I ∧ Closed_d M w P K ∧ traceAt K := by
  obtainₛ H,cut := ⟪U ∈ 𝒫(P) | ∃ L, finite_sat_l(w,L) ∧ L ⊆ I ∧
    (∀ T ∈ L, CantorMass.closed_sat_l(w,P,T)) ∧
    ∀ x ∈ P, x ∉ U → ∃ T ∈ L, x ∈ T⟫ using pairs
  obtain_dep ⟨U,hu,out⟩ := safe H (by
    intro i hi
    obtain_dep ⟨U,L,err,fl,li,cl,cov⟩ := tree_cover Z hw py random dense down hi
    exact ⟨U,(cut _).mpr ⟨err.1.1,L,fl,li,cl,cov⟩,err⟩)
  obtain_dep ⟨_,L,fl,li,cl,cov⟩ := (cut _).mp hu
  apply Classical.byContradiction
  intro miss
  have none : ∀ T', M'.mem T' (ι L) → ¬ InTree_d M' (ι w) T' x' := by
    intro T' h
    obtain_dep ⟨T,tl,rfl⟩ := (all _ _).mp h
    exact fun ht => miss ⟨T,li _ tl,cl _ tl,ht⟩
  obtain_dep ⟨n,hn,far⟩ := uniform_miss Z' nat (checked_finite Z Z' ι inj all fl) none
  refine out ⟨n,hn,?_⟩
  intro y yp xy
  obtain_dep ⟨a,ap,rfl⟩ := (all P _).mp yp
  apply (mem).mpr
  apply Classical.byContradiction
  intro au
  obtain_dep ⟨T,tl,at'⟩ := cov a ap au
  exact far _ ((mem).mpr tl) _ ((mem).mpr at') xy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
