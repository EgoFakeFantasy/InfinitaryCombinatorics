import Formalizations.UniversalNull.CompareSections
import Formalizations.UniversalNull.SectionBoolean

/-! The section maps on either side of a ground extension form a commuting square with the closed-core embedding. Equality of the enlarged events reflects equality of the original sections. -/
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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
variable (ord : Cond_order_d M B R B)
    {Ξ : N₁.Domain → Prop} (gg : Generic_d N₁ (ι B) (ι R) (ι B) Ξ)
local_alias "Old" => extension_l M zf B R B (fun p => Ξ (ι p))
local_alias "New" => extension_l N₁ (ZFC.models_zf_l Z') (ι B) (ι R) (ι B) Ξ
local_alias "qv" => Qval_d M B R B (fun p => Ξ (ι p))
local_alias "qv'" => Qval_d N₁ (ι B) (ι R) (ι B) Ξ
open Samples Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh RandomInput
variable (step : Two_step_d M B R B b A T W C S) (big : Cond_order_d M C S C)
    (reg : Forest.Regular_d M C S D V z) (alg : BooleanZF.Cba_d pairs D V z)
    (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)
    (ck : Check_d M b w k) (bn : BookName_d M B R k t l)
    (ev : PoolEval_d M B b W r) (ng : Gname_d (M := M) B b G) (fu : fn U D Q)
    (codes : ∀ Y u, ent Y u U → RepresentativeName_d M u Y B R b k t A G r)
variable {P' A' T' t' W' C' S' D' V' k' z' h' O' : N₁.Domain}
    (py' : N₁.IsPowerSetOf P' (ι w))
    (names' : FactorNames_d N₁ (ι B) (ι R) A' T' t')
    (step' : Two_step_d N₁ (ι B) (ι R) (ι B) (ι b) A' T' W' C' S')
    (big' : Cond_order_d N₁ C' S' C') (reg' : Forest.Regular_d N₁ C' S' D' V' z')
    (alg' : BooleanZF.Cba_d target D' V' z')
    (ck' : Check_d N₁ (ι b) (ι w) k')
    (varied : Varying_d N₁ (ι D) (ι U) (ι B) (ι R) k' t' (ι l) C' O')
    (ff : N₁.IsSetFunctionFromTo target h' (ι D) D')
    (map : ∀ a Y, Entry_d N₁ a Y h' ↔ N₁.mem a (ι D) ∧ EventClosure_d N₁ C' S' O' a Y)
local_alias "ordN" => image_cond_order_l kp Z'.1 ι inj full ord
local_alias "gs" => old_generic Z Z' ι inj full gg
local_alias "oz" => preserves_zfc_l ord Z gs
local_alias "nz" => preserves_zfc_l ordN Z' gg
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "hitOld" => Prefix.InFiber M Z B R (fun p => Ξ (ι p))
local_alias "hitNew" => Prefix.InFiber N₁ Z' (ι B) (ι R) Ξ
variable (e : M.Domain → (Old).Domain) (ee : Function.Injective e)
    (ef : ∀ a y, (Old).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ce : ∀ a v, Check_d M b a v → qv v (e a))
    (e' : N₁.Domain → (New).Domain) (ei' : Function.Injective e')
    (ef' : ∀ a y, (New).mem y (e' a) ↔ ∃ x, N₁.mem x a ∧ e' x = y)
    (ce' : ∀ a v, Check_d N₁ (ι b) a v → qv' v (e' a))
    (j : (Old).Domain → (New).Domain) (ji : Function.Injective j)
    (jf : ∀ a y, (New).mem y (j a) ↔ ∃ x, (Old).mem x a ∧ j x = y)
    (jv : ∀ s a, qv s a → qv' (ι s) (j a))
variable {P₀ A₀' T₀' L₀' E₀' Γ X₀' Y₀' H₀' K₀' z₀' g₀' : (Old).Domain}
    {P₁ A₁' T₁' X₁' Y₁' H₁' K₁' z₁' g₁' : (New).Domain}
    (va : qv A A₀') (vt : qv T T₀') (vp : qv t P₀)
    (va' : qv' A' A₁') (vt' : qv' T' T₁') (vp' : qv' t' P₁)
    (gb : Ξ (ι b)) (vl : qv l L₀') (vr : qv r E₀') (vg : qv G Γ)
variable (nr : Name_d M B r)
    (seq : Nat → N₁.Domain) (onto : Function.Surjective seq)

def LinkedSections (D : M.Domain) (V : M.Domain) (z : M.Domain)
    (D' V' z' h' : N₁.Domain) : Prop :=
  ∃ (e' : N₁.Domain → (New).Domain) (K H a F G : (New).Domain),
    Function.Injective e' ∧ (∀ x y, (New).mem y (e' x) ↔ ∃ u, N₁.mem u x ∧ e' u = y) ∧
    BooleanZF.Cba_d (ip nz) K H a ∧ BooleanZF.Bh_d (ip nz) (e' D') (e' V') (e' z') K H a F ∧
    BooleanZF.Bh_d (ip nz) (e' (ι D)) (e' (ι V)) (e' (ι z)) K H a G ∧
    (∀ Y, N₁.mem Y D' → ∀ y, Entry_d New (e' Y) y F ↔ ∀ s, (New).mem s y ↔ hitNew Y s) ∧
    (∀ X Y, Entry_d N₁ X Y h' → ∀ y, Entry_d New (e' X) y G → Entry_d New (e' Y) y F) ∧
    ∀ X Y Y', Entry_d N₁ (ι X) Y' h' → Entry_d N₁ (ι Y) Y' h' →
      ∀ s, hitOld X s ↔ hitOld Y s

include Z Z' hw py inj full ord gg step big reg alg names ck bn ev ng fu codes py' names' step' big'
  reg' alg' ck' varied ff map ee ef ce ei' ef' ce' ji jf jv va vt vp va' vt' vp' gb vl vr vg in
theoremₛ link_sections_with_zero :
    (∀ X Y', Entry_d N₁ (ι X) Y' h' → (∀ s, ¬ hitOld X s) → ∀ s, ¬ hitNew Y' s) ∧
    LinkedSections Z Z' ι inj full ord gg D V z D' V' z' h' := by
  have rnd := Prefix.read_full_random Z ord gs e hw py names ee ef step.base gb va vt vp
  have nat := (checked_law Z oz e ee ef hw py).1
  have hn := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  have rnd' := Prefix.read_full_random Z' ordN gg e' hn py' names' ei' ef' step'.base gb va' vt' vp'
  have nat' := (checked_law Z' nz e' ei' ef' hn py').1
  have book := read_book Z ord gs vp vl bn (ce w k ck)
  have ew := checked_commutes Z Z' ι inj full step e ce e' ce' j jv w
  obtain_dep ⟨K,H,a,fa,em,od,ba⟩ := ropen_completion_l (ZFC.models_zf_l oz) rnd.2.2.1
  have ro : Forest.Regular_d (Old) A₀' T₀' K H a := ⟨fa,em,od⟩
  obtain_dep ⟨g,data⟩ := exhaustive_probability oz _ _ _ _ _ _ _ nat rnd ro ba
  obtain_dep ⟨K',H',a',fa',em',od',ba'⟩ := ropen_completion_l (ZFC.models_zf_l nz) rnd'.2.2.1
  have ro' : Forest.Regular_d (New) A₁' T₁' K' H' a' := ⟨fa',em',od'⟩
  obtain_dep ⟨g',data'⟩ := exhaustive_probability nz _ _ _ _ _ _ _ nat' rnd' ro' ba'
  obtain_dep ⟨F₀,ff₀,read₀⟩ := section_map Z ord step big reg gs va vt gb rnd.2.2.1 ro e ee ef
    (gname_value_l zf ord gs ng vg e ce) ce
  obtain_dep ⟨gName,gp⟩ := gname_exists_l (ZFC.models_zf_l Z') step'.base
  obtain_dep ⟨Γ',gv⟩ := name_value_l (R := ι R) (z := ι B) (U := Ξ) gp.1
  obtain_dep ⟨F₁,ff₁,read₁⟩ := section_map Z' ordN step' big' reg' gg va' vt' gb rnd'.2.2.1 ro' e'
    ei' ef' (gname_value_l (ZFC.models_zf_l Z') ordN gg gp gv e' ce') ce'
  have sec₀ := section_boolean Z ord step big reg alg gs va vt gb rnd.2.2.1 ro ba e ee ef hw nat ff₀ read₀
  have sec₁ := section_boolean Z' ordN step' big' reg' alg' gg va' vt' gb rnd'.2.2.1 ro' ba' e' ei' ef'
    hn nat' ff₁ read₁
  obtain_dep ⟨L,hom,mono,cores,_⟩ := core_bridge oz nz j ji jf nat rnd.2.1.1 (ew.symm ▸ nat')
    (ew.symm ▸ rnd'.2.1.1) rnd ro ba data (ew.symm ▸ rnd') ro' ba' (ew.symm ▸ data') book
  have sq {X Y' x y} (xy : Entry_d N₁ (ι X) Y' h') (xx : Entry_d Old (e X) x F₀)
      (yy : Entry_d New (e' Y') y F₁) : Entry_d New (j x) y L := by
    apply (cores _ (ff₀.output_mem_of_pairMember xx) _).mpr
    exact compare_sections Z hw py Z' ι inj full ord gg step reg names ck bn ev ng fu codes py'
      names' step' big' reg' ck' varied ff map e ee ef ce e' ei' ef' ce' j ji jf jv va vt vp va' vt' vp'
      gb vl vr vg xy ((read₀ _ ((im).mp (ff.input_mem_of_pairMember xy)) _).mp xx)
      ((read₁ _ (ff.output_mem_of_pairMember xy) _).mp yy)
  constructor
  · intro X Y' xy empty s hy
    have hx := (im).mp (ff.input_mem_of_pairMember xy)
    have xa := (read₀ X hx a).mpr (fun u => ⟨fun h => (em _ h).elim,fun h => (empty u h).elim⟩)
    obtain_dep ⟨y,_,yy⟩ := ff₁.2.2 _ ((image_member_l e' ei' ef').mpr (ff.output_mem_of_pairMember xy))
    have zero : y = a' := hom.function.1.2 _ _ _ (sq xy xa yy) hom.zero
    exact em' s (zero ▸ ((read₁ _ (ff.output_mem_of_pairMember xy) _).mp yy s).mpr hy)
  obtain_dep ⟨G',comp,rel⟩ := finite_composite nz (check_hom oz nz j ji jf sec₀) hom
  have commute := checked_commutes Z Z' ι inj full step e ce e' ce' j jv
  rw [commute D,commute V,commute z] at comp
  refine ⟨e',K',H',a',F₁,G',ei',ef',ba',sec₁,comp,read₁,?_,?_⟩
  · intro X Y' xy y gy
    obtain_dep ⟨Y,hy,rfl⟩ := (full _ _).mp (ff.input_mem_of_pairMember xy)
    obtain_dep ⟨x,_,xx⟩ := ff₀.2.2 _ ((image_member_l e ee ef).mpr hy)
    obtain_dep ⟨u,_,yu⟩ := ff₁.2.2 _ ((image_member_l e' ei' ef').mpr (ff.output_mem_of_pairMember xy))
    have key := (image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l oz))) (nz).1 _ _ _).mp xx
    rw [commute Y] at key
    have gu := (rel _ _).mpr ⟨j x,key,sq xy xx yu⟩
    exact comp.function.1.2 _ _ _ gu gy ▸ yu
  intro X Y Y' ax by' s
  have hx := (im).mp (ff.input_mem_of_pairMember ax)
  have hy := (im).mp (ff.input_mem_of_pairMember by')
  obtain_dep ⟨x,_,xx⟩ := ff₀.2.2 _ ((image_member_l e ee ef).mpr hx)
  obtain_dep ⟨y,_,yy⟩ := ff₀.2.2 _ ((image_member_l e ee ef).mpr hy)
  obtain_dep ⟨u,_,yu⟩ := ff₁.2.2 _ ((image_member_l e' ei' ef').mpr (ff.output_mem_of_pairMember ax))
  have same := ji (mono _ _ _ (sq ax xx yu) (sq by' yy yu))
  exact ((read₀ X hx x).mp xx s).symm.trans ((read₀ Y hy x).mp (same.symm ▸ yy) s)

include Z Z' hw py inj full ord gg step big reg alg names ck bn ev ng fu codes py' names' step' big'
  reg' alg' ck' varied ff map ee ef ce ei' ef' ce' ji jf jv va vt vp va' vt' vp' gb vl vr vg in
theoremₛ link_sections : LinkedSections Z Z' ι inj full ord gg D V z D' V' z' h' := by
  exact (link_sections_with_zero Z hw py Z' ι inj full ord gg step big reg alg names ck bn ev ng fu codes py'
    names' step' big' reg' alg' ck' varied ff map e ee ef ce e' ei' ef' ce' j ji jf jv
    va vt vp va' vt' vp' gb vl vr vg).2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
