import Formalizations.UniversalNull.HalfDensity
import Formalizations.UniversalNull.FiniteRequirements

/-! Dyadic cells are nested or disjoint. The internal induction keeps all clopen test regions, so contained cells need no enumeration or disjointification. -/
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
open Forest Insertion Support Prefix RandomInput
local_alias "half" => AtMostHalf_d pairs w P
local_alias "clop" => Clopen_d M w P

include hw in
theoremₛ no_hits_half (cu : clop U) (none : ∀ x, M.mem x s → ¬ M.mem x U) :
    half U s := by
  intro i hi
  obtain_dep ⟨E,err,empty⟩ := empty_error Z hw P i
  obtainₛ f,ff,_read := ⟪x ∈ E ↦ y ∈ U | y ∈ U ∧ y = x⟫ using pairs
  case total => exact fun x hx => (empty _ hx).elim
  refine ⟨E,E,U,err,⟨err.1.1,i,hi,fun x hx => (empty _ hx).elim⟩,cu,
    ⟨fun x => ⟨Or.inr,fun h => h.resolve_left (empty x)⟩,fun x hx => (empty x hx).elim⟩,
    ⟨i,hi,f,⟨ff,fun _ _ _ e => (empty _ (ff.input_mem_of_pairMember e)).elim⟩,
      fun _ _ e => (empty _ (ff.input_mem_of_pairMember e)).elim⟩,
    fun x hx u => (none x hx u).elim⟩

variable (M : Structure.{u}) in
set_predicate DyadicBox_d / dyadicBox_m (w P U) in M :=
  ⟪∃ n ∈ w, ∃ a ∈ P, CantorMass.tube_sat_l(P,n,a,U)⟫

include Z hw in
theoremₛ box_nested (a : DyadicBox_d M w P X) (b : DyadicBox_d M w P Y)
    (hx : M.mem x X) (hy : M.mem x Y) : M.MemberSubset X Y ∨ M.MemberSubset Y X := by
  obtain ⟨n,hn,_,_,cx⟩ := a
  obtain ⟨m,hm,_,_,cy⟩ := b
  have go (mn : M.MemberSubset m n) : M.MemberSubset X Y := by
    intro y yx
    obtain ⟨hp,h⟩ := (cx _).mp yx
    exact (cy _).mpr ⟨hp,link ((cy _).mp hy).2 (trim mn (link (flip ((cx _).mp hx).2) h))⟩
  rcases (hw.isOrdinal kp).compare_eq_l Z.1 hn hm with rfl|nm|mn
  · exact .inl (go (fun _ h => h))
  · right
    intro y yy
    obtain ⟨hp,h⟩ := (cy _).mp yy
    exact (cx _).mpr ⟨hp,link ((cx _).mp hx).2
      (trim (((hw.isOrdinal kp).mem hm).transitive.memberSubset nm)
        (link (flip ((cy _).mp hy).2) h))⟩
  exact .inl (go (((hw.isOrdinal kp).mem hn).transitive.memberSubset mn))

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate HalfCover_d / halfCover_m (w P s J) in M using I₀ :=
  ⟪∀ U, CantorMass.clopen_sat_l(w,P,U) →
    (∀ x ∈ s, x ∈ U → ∃ Y ∈ J, Y ⊆ U ∧ x ∈ Y) → atMostHalf_sat_l(w,P,U,s)⟫

include hw py in
theoremₛ half_cover (small : fin I)
    (boxes : ∀ Y, M.mem Y I → DyadicBox_d M w P Y ∧ half Y s) :
    HalfCover_d pairs w P s I := by
  obtainₛ Q,pq := ⟪𝒫(I)⟫
  obtainₛ F,test := ⟪J ∈ Q | halfCover_sat_l(w,P,s,J)⟫ using pairs
  refine finite_requirements Z hw small pq test ?_ ?_
  · intro J empty U cu cov
    apply no_hits_half Z hw cu
    intro x hx xu
    obtain ⟨Y,hy,_⟩ := cov x hx xu
    exact empty _ hy
  intro J X L ji xi ih ins U cu cov
  by_cases good : M.MemberSubset X U ∧ ¬ ∃ Y, M.mem Y J ∧ M.MemberSubset Y U ∧ M.MemberSubset X Y
  · obtain ⟨box,hx⟩ := boxes X xi
    obtain ⟨n,hn,a,_,cyl⟩ := box
    obtainₛ V,cut := ⟪x ∈ U | x ∉ X⟫
    have parts : TwoParts_d M U X V := by
      refine ⟨fun x => ⟨fun xu => Classical.byCases Or.inl
        (fun h => Or.inr ((cut _).mpr ⟨xu,h⟩)),
        fun h => h.elim (good.1 x) (fun g => ((cut _).mp g).1)⟩,fun _ h g => ((cut _).mp g).2 h⟩
    refine half_add Z hw py parts hx (ih V (clopen_diff Z hw cu (clopen_tube hn cyl) cut) ?_)
    intro x xs xv
    obtain ⟨xu,nx⟩ := (cut _).mp xv
    obtain ⟨Y,yl,yu,xy⟩ := cov x xs xu
    rcases (ins _).mp yl with yj|rfl
    · refine ⟨Y,yj,fun t ty => (cut _).mpr ⟨yu t ty,?_⟩,xy⟩
      intro tx
      exact (box_nested Z hw (boxes Y (ji _ yj)).1 (boxes X xi).1 ty tx).elim
        (fun yx => nx (yx x xy)) (fun e => good.2 ⟨Y,yj,yu,e⟩)
    exact (nx xy).elim
  apply ih U cu
  intro x xs xu
  obtain ⟨Y,yl,yu,xy⟩ := cov x xs xu
  rcases (ins _).mp yl with yj|rfl
  · exact ⟨Y,yj,yu,xy⟩
  obtain ⟨T,tj,tu,xt⟩ := Classical.byContradiction (fun h => good ⟨yu,h⟩)
  exact ⟨T,tj,tu,xt x xy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
