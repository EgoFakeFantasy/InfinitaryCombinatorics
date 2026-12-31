import Formalizations.UniversalNull.SwitchedMarks
import Formalizations.UniversalNull.DigitCuts
import Formalizations.UniversalNull.SlicePartition
import Formalizations.UniversalNull.CutProfile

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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T) (wb : M.mem W B)
    (hx : M.mem x A) (st : State_d pairs B S z U)
variable (sw : SwitchedTable_d pairs w A B S z W T Q)
    (pan : Panel_d pairs B S z J F) (col : Column_d pairs w J F T x f)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)

include hw alg tab hx sw in
theoremₛ switched_separate (apart : SeparateMarks_d M w B S z T x) :
    SeparateMarks_d M w B S z Q x := by
  intro n hn k hk l hl y hy v hv my mv d hd dy dv nz
  obtain_dep ⟨U,st,du⟩ := state_through Z hw ((boolean_iff Z).mpr alg.toBoolean_d).1 hd nz
  obtain_dep ⟨X,hX,mx,_⟩ := tab _ hx _ hn _ hk
  obtain_dep ⟨Y,hY,ml,_⟩ := tab _ hx _ hn _ hl
  have yu := st.2.1 _ du _ hy dy
  have vu := st.2.1 _ du _ hv dv
  have left := (sw.2 _ hx _ hn _ hk _ _ mx my).2 _ st
  have right := (sw.2 _ hx _ hn _ hl _ _ ml mv).2 _ st
  by_cases yes : M.mem W U
  · obtain_dep ⟨a,m⟩ := alg.meet X Y hX hY
    have au := (st.2.2.1 _ hX _ hY _ m).mpr ⟨(left.1 yes).mp yu,(right.1 yes).mp vu⟩
    have le := meet_bounds_d pairs alg.order m
    exact apart _ hn _ hk _ hl _ hX _ hY mx ml _ m.1 le.1 le.2 (fun eq => st.1.2.1 (eq ▸ au))
  exact Z.1.eq_of_same_members _ _ fun i =>
    iff_of_false ((left.2 yes).mp yu i) ((right.2 yes).mp vu i)

include Z in
theoremₛ zero_entry (val : UnitReal_d pairs w r) (no : ¬ NonzeroValue_d M r)
    (hn : M.mem n w) : ent n k r ↔ ∀ i, ¬ M.mem i k := by
  refine ⟨fun nk i hi => no ⟨n,k,nk,i,hi⟩,?_⟩
  intro empty
  obtain_dep ⟨l,_,nl⟩ := val.1.2.2 _ hn
  have lk : l = k := Z.1.eq_of_same_members _ _ fun i =>
    iff_of_false (fun il => no ⟨n,l,nl,i,il⟩) (empty i)
  exact lk ▸ nl

include tab hx sw pan col in
theoremₛ switched_column (cut : CutProfile_d pairs w J F f W g) :
    Column_d pairs w J F Q x g := by
  refine ⟨cut.1,?_⟩
  intro j hj U r ju jr
  have st := pan.choose_spec.2.2 _ _ ju
  have bound := (cut.1 _ hj).choose_spec
  have hr : UnitReal_d pairs w r := bound.2.2 _ jr ▸ bound.2.1
  refine ⟨hr,?_⟩
  intro n hn k hk
  obtain_dep ⟨X,_,mx,xx⟩ := tab _ hx _ hn _ hk
  obtain_dep ⟨Y,_,my,yy⟩ := sw.1 _ hx _ hn _ hk
  have test := (sw.2 _ hx _ hn _ hk _ _ mx my).2 _ st
  have out : (∃ d, M.mem d U ∧ Mark_d M Q x n k d) ↔ M.mem Y U :=
    ⟨fun ⟨_,du,md⟩ => (yy _ md).symm ▸ du,fun yu => ⟨Y,yu,my⟩⟩
  rw [out]
  have spec := cut.2 _ hj _ jr
  by_cases yes : M.mem W U
  · rw [test.1 yes,(col.2 _ hj _ _ ju (spec.1 ((vote_at Z pan ju _).mpr yes))).2 _ hn _ hk]
    exact ⟨fun ⟨_,du,md⟩ => (xx _ md).symm ▸ du,fun xu => ⟨X,xu,mx⟩⟩
  exact (zero_entry Z hr (spec.2 fun h => yes ((vote_at Z pan ju _).mp h)) hn).trans
    (test.2 yes).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
