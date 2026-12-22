import Formalizations.UniversalNull.LiftTwoStep
import Formalizations.UniversalNull.OldOpen
import Formalizations.UniversalNull.SectionBase

/-! The section comparison on old events commutes with the two base embeddings. The reverse order is obtained on complements. -/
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
variable (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
    {K' H' F' E' f' X' Y' : N₁.Domain}
    (pr' : Projection_d target C' S' (ι B) (ι R) f')
    (coord' : ∀ x p, Entry_d N₁ x p f' ↔ N₁.mem x C' ∧ ∃ s, KPair_d N₁ x p s)
    (base' : Forest.Regular_d N₁ (ι B) (ι R) K' H' z') (emb' : Embedding_d target C' f' K' H' z' D' V' F' E')

include Z Z' hw py inj full ord step big reg alg top names ck bn ev ng fu codes py' names' step' big'
  reg' alg' ck' varied ff map nr gg in
theoremₛ transport_zero : ∀ X Y', Entry_d N₁ (ι X) Y' h' → (∀ s, ¬ hitOld X s) → ∀ s, ¬ hitNew Y' s := by
  obtain_dep ⟨p,gp⟩ := (gs).inhabited
  have gb : Ξ (ι b) := (gs).upward _ _ gp step.base (top _ ((gs).proper _ gp).1)
  obtain_dep ⟨e,ce,ef,ee⟩ := check_map_l ord zf gs gb
  obtain_dep ⟨e',ce',ef',ei'⟩ := check_map_l ordN (ZFC.models_zf_l Z') gg gb
  obtain_dep ⟨j,ji,jf,jv⟩ := checked_extension Z Z' ι inj full ord gg
  obtain_dep ⟨A₀',va⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) names.1
  obtain_dep ⟨T₀',vt⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) names.2.1
  obtain_dep ⟨P₀,vp⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) names.2.2.1
  obtain_dep ⟨L₀',vl⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) bn.1
  obtain_dep ⟨E₀',vr⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) nr
  obtain_dep ⟨Γ,vg⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) ng.1
  obtain_dep ⟨A₁',va'⟩ := name_value_l (R := ι R) (z := ι B) (U := Ξ) names'.1
  obtain_dep ⟨T₁',vt'⟩ := name_value_l (R := ι R) (z := ι B) (U := Ξ) names'.2.1
  obtain_dep ⟨P₁,vp'⟩ := name_value_l (R := ι R) (z := ι B) (U := Ξ) names'.2.2.1
  exact (link_sections_with_zero Z hw py Z' ι inj full ord gg step big reg alg names ck bn ev ng fu codes py'
      names' step' big' reg' alg' ck' varied ff map e ee ef ce e' ei' ef' ce' j ji jf jv
    va vt vp va' vt' vp' gb vl vr vg).1

include Z Z' hw py inj full ord step big reg alg top names ck bn ev ng fu codes py' names' step' big'
  reg' alg' ck' varied ff map nr onto pr coord base emb pr' coord' base' emb' in
theoremₛ lift_two_step_base_le
    (η : ent X Y F) (xy : Entry_d N₁ (ι Y) Y' h') (ex : Entry_d N₁ (ι X) X' F') :
    Entry_d N₁ Y' X' V' := by
  have hn := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  apply order_by_sections Z' ordN step' big' reg' hn py' names'
    (ff.output_mem_of_pairMember xy) (emb'.1.function.output_mem_of_pairMember ex)
  intro p hp hp'
  obtain_dep ⟨Ξ,gg,gp⟩ := internal_generic_l ordN seq onto hp (proper Z' hp)
  have gb : Ξ (ι b) := gg.upward _ _ gp step'.base hp'
  have oldG := old_generic Z Z' ι inj full gg
  obtain_dep ⟨A₀',va⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) names.1
  obtain_dep ⟨T₀',vt⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) names.2.1
  obtain_dep ⟨A₁',va'⟩ := name_value_l (R := ι R) (z := ι B) (U := Ξ) names'.1
  obtain_dep ⟨T₁',vt'⟩ := name_value_l (R := ι R) (z := ι B) (U := Ξ) names'.2.1
  refine ⟨Ξ,gg,gp,?_⟩
  intro s h
  apply (section_base Z' ordN step' big' pr' coord' base' emb' gg va' vt' gb ex _).mpr
  constructor
  · apply (two_step_fiber_l ordN (ZFC.models_zf_l Z') gg step' gb va' _).mpr
    obtain ⟨u,p,t,uy,gp,up,vt⟩ := h
    exact ⟨u,p,t,(((reg'.1 _).mp (ff.output_mem_of_pairMember xy)).1 u uy).1,gp,up,vt⟩
  apply Classical.byContradiction
  intro no
  refine transport_zero Z hw py Z' ι inj full ord gg step big reg alg top names ck bn ev ng fu codes py'
      names' step' big' reg' alg' ck' varied ff map nr _ _ xy ?_ s h
  intro q hq
  obtain ⟨p,gp,px⟩ := ((section_base Z ord step big pr coord base emb oldG va vt gb η q).mp hq).2
  exact no ⟨ι p,gp,(im).mpr px⟩

include Z Z' hw py inj full ord step big reg alg top names ck bn ev ng fu codes py' names' step' big'
  reg' alg' ck' varied ff map nr onto pr coord base emb pr' coord' base' emb' in
theoremₛ lift_two_step_base
    (baseAlg : BooleanZF.Cba_d pairs K H z) (baseAlg' : BooleanZF.Cba_d target K' H' z')
    (hom : BooleanZF.Bh_d target (ι D) (ι V) (ι z) D' V' z' h')
    (η : ent X Y F) (xy : Entry_d N₁ (ι Y) Y' h') (ex : Entry_d N₁ (ι X) X' F') :
    Y' = X' := by
  have eqz : z' = ι z := by
    apply Z'.1.eq_of_same_members
    intro u
    exact ⟨fun h => (reg'.2.1 _ h).elim,fun h => by
      obtain ⟨x,hx,_⟩ := (full _ _).mp h
      exact (reg.2.1 _ hx).elim⟩
  subst z'
  have hx := emb.1.function.input_mem_of_pairMember η
  obtain_dep ⟨U,nu⟩ := baseAlg.imp X z hx baseAlg.bot_mem
  obtain_dep ⟨Yc,hc,yc⟩ := emb.1.function.2.2 _ nu.1
  have nc := old_complement Z Z' ι inj full ord base baseAlg base' baseAlg' hx nu
  obtain_dep ⟨Xc',_,xc'⟩ := emb'.1.function.2.2 _ nc.1
  obtain_dep ⟨Yc',_,yc'⟩ := ff.2.2 _ ((im).mpr hc)
  have ny := hom.neg _ _ _ _ xy yc' ((transfer_imp Z Z' ι inj full).mp (emb.1.neg _ _ _ _ η yc nu))
  have nx := emb'.1.neg _ _ _ _ ex xc' nc
  have hy' := ff.output_mem_of_pairMember xy
  have hx' := emb'.1.function.output_mem_of_pairMember ex
  apply alg'.order.antisymm _ _ hy' hx'
  · exact lift_two_step_base_le Z hw py Z' ι inj full ord step big reg alg top names ck bn ev ng fu codes py'
      names' step' big' reg' alg' ck' varied ff map nr seq onto pr coord base emb pr' coord' base' emb' η xy ex
  apply (alg'.toBoolean_d.neg_order_l target hy' hx' ny nx).mp
  exact lift_two_step_base_le Z hw py Z' ι inj full ord step big reg alg top names ck bn ev ng fu codes py'
      names' step' big' reg' alg' ck' varied ff map nr seq onto pr coord base emb pr' coord' base' emb' yc yc' xc'

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
