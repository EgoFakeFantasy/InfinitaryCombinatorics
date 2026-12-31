import Formalizations.UniversalNull.ClopenEstimate
import Formalizations.UniversalNull.ExhaustiveProbability

/-! The price of a clopen event never exceeds the fair
word-count ratio. The vote test is made on the actual full algebra. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal

variable (hw : M.IsOmega w) (random : Full_d pairs w P D V)
    (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (pan : Panel_d pairs B S z D F)
    (through : ∀ Y, M.mem Y D → ∀ a, M.mem a B → M.mem Y a → Vote_d M F a Y)
variable (tr : Trials_d pairs w D I L)
    (tail : ∀ W, M.mem W L ↔ M.MemberSubset W I ∧ CellTail_d pairs w P D I W)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H) (sub : M.MemberSubset L H)
    (pr : Probability_d pairs w B S z g) (lim : ∀ a r, ent a r g → Limit_d pairs w H F a r)

include hw tr tail ultra sub lim in
theoremₛ price_trial (xd : M.mem X D) (ar : ent a r g) (pi : ent p i r)
    (d : Mesh Z hw) : ∃ Q U n T, M.mem Q I ∧ Error_d pairs w P d.val U ∧ M.mem n w ∧
      M.mem X T ∧ UniformCells_d M P T U n ∧ ResidualCells_d pairs w P D U n Q ∧
      CountCell_d pairs F a p i Q := by
  obtainₛ T,one := ⟪{X}⟫
  obtain ⟨e,empty,_⟩ := hw.1.1
  have ft := ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty) (a := X)
    (fun y => (one y).trans ⟨Or.inr,fun h => h.elim (fun v => (empty y v).elim) id⟩)
  let k := d.val
  obtainₛ W,cut := ⟪Q ∈ I | ∃ U, CantorMass.error_sat_l(w,P,k,U) ∧ ∃ n ∈ w,
    uniformCells_sat_l(P,T,U,n) ∧ residualCells_sat_l(w,P,D,U,n,Q)⟫ using pairs
  have wl := (tail W).mpr ⟨fun _ h => ((cut _).mp h).1,T,
    fun Y h => ((one Y).mp h).symm ▸ xd,ft,_,d.mem,
    fun Q qi U err n hn unif cells => (cut Q).mpr ⟨qi,U,err,n,hn,unif,cells⟩⟩
  obtain ⟨Y,yh,ok⟩ := (lim _ _ ar).2 _ _ pi
  obtain ⟨Q,qi,qy,qw⟩ := common_trial ultra yh (sub _ wl)
  obtain ⟨_,U,err,n,hn,unif,cells⟩ := (cut Q).mp qw
  exact ⟨Q,U,n,T,qi,err,hn,(one X).mpr rfl,unif,cells,ok Q qy⟩

include hw random reg in
theoremₛ clopen_upper (data : CellPrice_d pairs w P D B S z g)
    (xp : M.MemberSubset X P) (hn : M.mem n w) (dec : Decided_d M P X n)
    (rep : Represents_d pairs w P D X a) (ar : ent a r g)
    (wa : Words_d M n X A) (pw : pow W n) (fa : fin A) (fw : fin W)
    (p i : Mesh Z hw) (pi : ent p.val i.val r) :
    i * size Z hw fw ≤ p * size Z hw fa := by
  obtain ⟨pr,_,I,L,H,F,tr,pan,vote,tail,ultra,sub,lim⟩ := data
  obtain ⟨_,_,ff⟩ := pr.1
  have ha := ff.input_mem_of_pairMember ar
  by_cases zero : a = z
  · have no := (pr.2.1 _ _ ar).2.1 zero _ _ pi
    have eq : i = 0 := Mesh.ext (Z.1.eq_of_same_members _ _ fun x =>
      ⟨fun h => (no x h).elim,fun h => (Mesh.empty x h).elim⟩)
    rw [eq,zero_mul]
    exact nonneg _
  have py := random.2.1.1
  have cl : Clopen_d M w P X := ⟨xp,n,hn,dec⟩
  have xd := positive_representative Z hw random reg zero
    (meas_open Z hw py (open_of_clopen cl)) rep
  apply remove_error (p * size Z hw fw)
  intro d
  obtain ⟨Q,U,k,T,qi,err,hk,test,unif,cells,mask⟩ :=
    price_trial Z hw tr tail ultra sub lim xd ar pi (d+1)
  obtain ⟨C,cut,dc⟩ := missing_set Z P U Q F k a
  obtain ⟨N,nu,cover⟩ := missing_cover Z hw random reg pan vote ha rep test unif cells cut
  have cp : M.MemberSubset C P := fun _ h => ((cut _).mp h).1
  obtainₛ E,diff := ⟪x ∈ C | x ∉ X⟫
  have tiny : Tiny_d pairs w d.val E := by
    obtain ⟨O,op,lt,small⟩ := nu.2 _ (d+1).mem
    obtain ⟨R,er,un⟩ := error_add Z hw py (d+1).mem (Mesh.succ d).predecessor_mem
      err (B := O) ⟨op,lt⟩
    apply er.2 E (clopen_diff Z hw ⟨cp,k,hk,dc⟩ cl diff)
    intro x xe
    obtain ⟨xc,no⟩ := (diff x).mp xe
    exact (un x).mpr (or_iff_not_imp_left.mpr fun xu => small _
      (Classical.byContradiction fun xn => no (cover x xc xu xn)))
  obtainₛ V,pv := ⟪𝒫(k)⟫
  obtain ⟨J,wj⟩ := words Z k C
  have fv := small_words Z hw hk pv
  have fj := words_finite Z hw hk wj
  have fq := (tr.1 _ qi).2.1
  obtain ⟨Y,sy,cell⟩ := mask
  have fy := slice_fin Z fq sy
  have b := (within_iff p i fq fy (slice_sub sy)).mp (within Z hw p.mem cell)
  obtain ⟨le,bc⟩ := missing_counts Z hw random hk cells cut wj pv sy fv fj fq fy
  exact word_upper Z hw py hn dec wa pw fa fw hk cp dc wj pv fj fv i p d
    (no_loss Z b.1 b.2.1 le bc) diff tiny

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
