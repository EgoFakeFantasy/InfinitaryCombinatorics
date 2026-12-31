import Formalizations.UniversalNull.RareTrial
import Formalizations.UniversalNull.RandomResidualPanel
import Formalizations.UniversalNull.FactorTrials

/-! The strict random state has a uniform absolute continuity bound
on every measurable event, using the actual internal modulus of the
Cantor measure. -/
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

include hw random reg in
theoremₛ positive_representative (a_ne : a ≠ z) (mx : Meas_d pairs w P X)
    (rep : Represents_d pairs w P D X a) : M.mem X D := by
  obtain ⟨Y,ya⟩ := Insertion.nonempty_open Z reg a_ne
  obtain ⟨yd,ax⟩ := (rep Y).mp ya
  obtain ⟨my,pos⟩ := (random.1 _).mp yd
  apply (random.1 X).mpr
  refine ⟨mx,?_⟩
  intro nu
  apply pos
  refine ⟨my.1,?_⟩
  intro i hi
  obtain ⟨j,sj,hj⟩ := hw.1.2 _ hi
  obtain ⟨U,eu,miss⟩ := ax _ hj
  obtain ⟨V,op,lt,xv⟩ := nu.2 _ hj
  obtain ⟨W,⟨ow,lw⟩,un⟩ := error_add Z hw random.2.1.1 hj sj.predecessor_mem eu (B := V) ⟨op,lt⟩
  exact ⟨W,ow,lw,fun x xy => (un _).mpr (or_iff_not_imp_right.mpr
    (fun nv => miss x xy (fun xx => nv (xv x xx))))⟩

include hw random reg pan through tr tail ultra sub pr lim in
theoremₛ small_digit (ha : M.mem a B) (rep : Represents_d pairs w P D X a)
    (hd : M.mem X D) (m : Mesh Z hw) (cheap : Bound_d pairs w P (m+1+1+1+1).val X)
    (ar : ent a r g) (mk : ent m.val k r) : ∀ i, ¬ M.mem i k := by
  obtainₛ T,one := ⟪{X}⟫
  obtain ⟨e,empty,_⟩ := hw.1.1
  have ft := ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty) (a := X)
    (fun y => (one y).trans ⟨Or.inr,fun h => h.elim (fun v => (empty y v).elim) id⟩)
  let p := m.val
  obtainₛ W,cut := ⟪Q ∈ I | ¬ enough_sat_l(F,p,a,Q)⟫ using pairs
  have wl : M.mem W L := by
    refine (tail W).mpr ⟨fun _ h => ((cut _).mp h).1,T,fun Y h => ((one Y).mp h).symm ▸ hd,
      ft,_,(m+1+1+1+1).mem,?_⟩
    intro Q qi U err n hn unif cells
    exact (cut Q).mpr ⟨qi,rare_trial Z hw random reg pan through m ha rep ((one X).mpr rfl)
      cheap err hn unif cells (tr.1 _ qi).2.1 (tr.1 _ qi).2.2⟩
  obtain ⟨V,vh,ok⟩ := (lim _ _ ar).2 _ _ mk
  obtain ⟨Q,qi,qv,qw⟩ := common_trial ultra vh (sub _ wl)
  have fq := (tr.1 _ qi).2.1
  let j : Mesh Z hw := ⟨k,(pr.2.1 _ _ ar).1.1.output_mem_of_pairMember mk⟩
  obtain ⟨Y,sy⟩ := slice_exists Z F a Q
  have bd := (slice_interval Z m j fq sy (ok Q qv)).1
  intro i hi
  apply ((cut Q).mp qw).2
  apply (rate_iff Z m fq).mpr
  rw [votes_eq Z hw fq sy]
  have pos := one_le ((pos_iff j).mpr ⟨i,hi⟩)
  have h := mul_le_mul_of_nonneg_right pos (Mesh.nonneg (size Z hw fq))
  rw [one_mul] at h
  exact le_trans h bd

def Controlled (Z : M.Models ZFC) (hw : M.IsOmega w) (P D B g : M.Domain) : Prop :=
  ∀ a X, M.mem a B → Meas_d pairs w P X → Represents_d pairs w P D X a →
    ∀ m : Mesh Z hw, Bound_d pairs w P (m+1+1+1+1).val X →
      ∀ r k, ent a r g → ent m.val k r → ∀ i, ¬ M.mem i k

include hw random reg alg in
theoremₛ controlled_price : ∃ g, Probability_d pairs w B S z g ∧ Controlled Z hw P D B g := by
  obtain ⟨I,L,F,tr,pan,pos,tail,vote⟩ := random_panel_data Z hw random reg alg
  obtain ⟨H,g,ultra,sub,pr,lim⟩ := averaging_in_model Z w B S z D I L F hw
    (Forest.finitary Z alg) pan tr pos
  refine ⟨g,pr,?_⟩
  intro a X ha mx rep m cheap r k ar mk
  by_cases zero : a = z
  · exact (pr.2.1 _ _ ar).2.1 zero _ _ mk
  exact small_digit Z hw random reg pan vote tr tail ultra sub pr lim ha rep
    (positive_representative Z hw random reg zero mx rep) m cheap ar mk

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
