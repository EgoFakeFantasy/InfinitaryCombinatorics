import Formalizations.UniversalNull.CoinCountable
import Formalizations.UniversalNull.FairProbability
import Formalizations.UniversalNull.LawZero

/-! Construct the fair-coin Borel probability. Its clopen values are the prescribed fractions of finite words, and its Borel null sets are exactly those defined by the library's open covers. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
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
variable (hw : M.IsOmega w) (py : pow P w)
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh
local_alias "val" => UnitReal_d pairs w
local_alias "bor" => Borel_d pairs w P
open RandomInput Samples.Disintegration
variable (rand : Full_d pairs w P D V) (reg : Forest.Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z)
    (pg : Probability_d pairs w B S z g) (exh : Exhaustive_d pairs w B S z g)

variable (tab : CoinTable_d pairs w P D g μ)

include hw rand reg alg pg exh tab in
theoremₛ coin_law : Law_d pairs w P μ := by
  have py := rand.2.1.1
  obtain ⟨_,_,fg⟩ := pg.1
  refine ⟨fun _ => coin_entry Z hw rand reg pg tab,?_,?_,?_,
    fun _ _ _ _ => coin_continuous Z hw rand reg alg pg exh tab⟩
  · intro X r s xr xs
    obtain ⟨_,a,xa,ar⟩ := (tab _ _).mp xr
    obtain ⟨_,b,xb,bs⟩ := (tab _ _).mp xs
    exact fg.1.2 _ _ _ ar (same_event Z xb xa ▸ bs)
  · intro X r xr
    obtain ⟨bx,a,xa,ar⟩ := (tab _ _).mp xr
    have hr := (pg.2.1 _ _ ar).1
    refine ⟨bx,hr,?_,?_⟩
    · intro sing
      apply (coin_zero Z hw rand reg pg tab xr).mpr
      by_cases pos : ∃ x, M.mem x X
      · obtain ⟨x,hx⟩ := pos
        exact singleton Z hw py (bx.1 x hx) (fun y hy => sing _ hy _ hx)
      obtain ⟨o,e,_⟩ := hw.1.1
      exact singleton Z hw py ((py o).mpr (fun i h => (e i h).elim))
        (fun x h => (pos ⟨x,h⟩).elim)
    rintro rfl t ht
    have top : ∀ b, M.mem b B → ent b a S := by
      intro b hb
      refine (reg.2.2 _ _).mpr ⟨hb,fg.input_mem_of_pairMember ar,?_⟩
      intro Y yb
      have yd := (((reg.1 _).mp hb).1 _ yb).1
      exact (xa Y).mpr ⟨yd,almost_incl Z hw _ ((rand.1 _).mp yd).1.1⟩
    apply from_error ht hr (0 : Mesh Z hw)
    intro n
    have eq : digit hr n = n := Mesh.ext ((pg.2.1 _ _ ar).2.2.1 top _ _ (digit_entry hr n))
    rw [eq,add_zero]
    exact digit_le ht n
  intro X Y U r s t xr ys ut sub diff
  obtain ⟨bx,a,xa,ar⟩ := (tab _ _).mp xr
  obtain ⟨by',b,yb,bs⟩ := (tab _ _).mp ys
  obtain ⟨bu,c,uc,ct⟩ := (tab _ _).mp ut
  have ab := fg.input_mem_of_pairMember ar
  have bb := fg.input_mem_of_pairMember bs
  have cb := fg.input_mem_of_pairMember ct
  refine pg.2.2 _ _ _ _ _ _ bs ct ar (events_disjoint Z hw rand reg alg bb cb yb uc
    (fun x xy xu => ((diff _).mp xu).2 xy)) (events_join Z hw rand reg alg bb cb ab
      (measurable Z hw py by') (measurable Z hw py bu) (measurable Z hw py bx) yb uc xa ?_)
  intro x
  rw [diff x]
  exact ⟨fun h => or_iff_not_imp_left.mpr fun out => ⟨h,out⟩,
    fun h => h.elim (sub x) And.left⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Haar_d / haar_m (w P μ) in M using I₀ :=
  ⟪Laws.law_sat_l(w,P,μ) ∧ (∀ X, borel_sat_l(w,P,X) →
      (Laws.negligible_sat_l(μ,X) ↔ CantorMass.null_sat_l(w,P,X))) ∧
    ∀ X r, entry_sat_l(X,r,μ) → ∀ n ∈ w, CantorMass.decided_sat_l(P,X,n) →
      ∀ A W, CantorMass.words_sat_l(n,X,A) → Formula.satisfies_isPowerSet_iff(W,n) →
        ∀ p i, entry_sat_l(p,i,r) → band_sat_l(p,i,W,A)⟫

include hw py in
theoremₛ haar : ∃ μ, Haar_d pairs w P μ := by
  obtain ⟨D,V,rand⟩ := full_order Z hw py
  obtain ⟨B,S,z,fam,empty,ord,alg⟩ := ropen_completion_l zf rand.2.2.1
  have reg : Forest.Regular_d M D V B S z := ⟨fam,empty,ord⟩
  obtain ⟨g,_,pg,exh,fair⟩ := fair_probability Z w P D V B S z hw rand reg alg
  obtain ⟨μ,tab⟩ := coin_table Z pg P D
  have ma := coin_law Z hw rand reg alg pg exh tab
  refine ⟨μ,ma,?_,?_⟩
  · intro X bx
    constructor
    · rintro ⟨r,xr,n⟩
      exact (coin_zero Z hw rand reg pg tab xr).mp n
    intro null
    obtain ⟨r,xr⟩ := ma.1 X bx
    exact ⟨r,xr,(coin_zero Z hw rand reg pg tab xr).mpr null⟩
  intro X r xr
  obtain ⟨bx,a,xa,ar⟩ := (tab _ _).mp xr
  exact fair a X r ar bx.1 xa

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
