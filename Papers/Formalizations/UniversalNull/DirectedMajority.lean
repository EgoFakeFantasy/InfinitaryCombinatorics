import Formalizations.UniversalNull.OldMajority
import Formalizations.UniversalNull.FiberUnion
import Formalizations.UniversalNull.RandomExhaustion
import Formalizations.UniversalNull.PrefixRemainder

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
open Forest Insertion
open RandomInput Prefix Support

include hw in
theoremₛ directed_pack (ne : ∃ s, M.mem s J)
    (dir : ∀ s, M.mem s J → ∀ t, M.mem t J → ∃ r, M.mem r J ∧
      M.MemberSubset s r ∧ M.MemberSubset t r)
    (fl : fin L) (sub : M.MemberSubset L J) :
    ∃ s, M.mem s J ∧ ∀ t, M.mem t L → M.MemberSubset t s := by
  obtainₛ U,pow := ⟪𝒫(L)⟫
  obtainₛ H,cut := ⟪K ∈ U | ∃ s ∈ J, ∀ t ∈ K, t ⊆ s⟫
  let good K := ∃ s, M.mem s J ∧ ∀ t, M.mem t K → M.MemberSubset t s
  apply Forest.finite_requirements Z hw fl pow (good := good) cut
  · intro K empty
    obtain ⟨s,sj⟩ := ne
    exact ⟨s,sj,fun t h => (empty t h).elim⟩
  rintro K t N _ tl ⟨s,sj,up⟩ ins
  obtain_dep ⟨r,rj,sr,tr⟩ := dir s sj t (sub t tl)
  refine ⟨r,rj,?_⟩
  intro u hu
  rcases (ins u).mp hu with uk | rfl
  · exact fun x h => sr x (up u uk _ h)
  exact tr

variable (rand : Full_d pairs w P A T) (sub : M.MemberSubset J A)
    (pred : ∀ s, M.mem s A → ∃ t, M.mem t J ∧ Cmp_d M A T A s t)
include hw rand sub pred in
theoremₛ predense_full (sup : Sup_d pairs w P J X) : Almost_d pairs w P P X := by
  have py := rand.2.1.1
  obtainₛ Y,cut := ⟪x ∈ P | x ∉ X⟫
  apply (almost_null Z (X := P) (fun _ h => h) cut).mpr
  apply Classical.byContradiction
  intro pos
  have hy := (rand.1 Y).mpr ⟨meas_diff Z hw py
    ((rand.1 P).mp rand.2.1.2.1).1 sup.1 cut,pos⟩
  obtain_dep ⟨t,ht,v,vy,vt⟩ := pred Y hy
  have incl := rand.2.1.2.2.2.1 v vy.1
  apply ((rand.1 v).mp vy.1).2
  refine ⟨((rand.1 v).mp vy.1).1.1,?_⟩
  intro i hi
  obtain_dep ⟨E,err,hit⟩ := sup.2.1 t ht i hi
  exact ⟨E,err.1,err.2,fun x h => hit x ((incl t (sub t ht)).mp vt _ h)
    ((cut x).mp ((incl Y hy).mp vy.2.2 _ h)).2⟩

include hw rand sub pred in
/-- A directed predense family of actual random conditions already contains
a condition of relative measure greater than half in the prescribed box. -/
theoremₛ directed_majority (cu : Clopen_d M w P U) (pos : ¬ Null_d pairs w P U)
    (dir : ∀ s, M.mem s J → ∀ t, M.mem t J → ∃ r, M.mem r J ∧
      M.MemberSubset s r ∧ M.MemberSubset t r) :
    ∃ s, M.mem s J ∧ ¬ AtMostHalf_d pairs w P U s := by
  have py := rand.2.1.1
  have large : ∃ i, M.mem i w ∧ ¬ Tiny_d pairs w i U := by
    apply Classical.byContradiction
    intro bad
    apply pos
    refine ⟨cu.1,fun i hi => ⟨U,open_of_clopen cu,light Z P ?_,fun _ h => h⟩⟩
    exact Classical.byContradiction fun no => bad ⟨i,hi,no⟩
  obtain_dep ⟨i,hi,heavy⟩ := large
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨k,sk,hk⟩ := hw.1.2 j hj
  obtain_dep ⟨l,sl,hl⟩ := hw.1.2 k hk
  have meas t ht := ((rand.1 t).mp (sub t ht)).1
  obtain_dep ⟨X,sup⟩ := supremum Z hw py meas
  obtain_dep ⟨V,ev,cov⟩ := predense_full Z hw rand sub pred sup l hl
  obtain_dep ⟨I, count, ij, un⟩ := sup.2.2
  obtain_dep ⟨W,_,L,ew,_,_,fl,li,hit⟩ := finite_approx Z hw py count (fun t ht => meas t (ij _ ht)) un hl
  obtain_dep ⟨t,tj,_⟩ := pred P rand.2.1.2.1
  obtain_dep ⟨s,sj',up⟩ := directed_pack Z hw ⟨t,tj⟩ dir fl (fun t h => ij _ (li t h))
  obtain_dep ⟨E,err,both⟩ := error_add Z hw py hl sl.predecessor_mem ev ew
  refine ⟨s,sj',high_of_thick Z hw py heavy hj sj.predecessor_mem hk sk.predecessor_mem err ?_⟩
  intro x hx no
  have xx : M.mem x X := Classical.byContradiction fun h =>
    no ((both x).mpr (.inl (cov x (cu.1 x hx) h)))
  obtain_dep ⟨u,ul,xu⟩ := hit x xx (fun h => no ((both x).mpr (.inr h)))
  exact up u ul x xu

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
