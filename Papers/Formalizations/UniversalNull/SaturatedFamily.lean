import Formalizations.UniversalNull.Mixture
import Formalizations.UniversalNull.GenericBoolean
import CantorBook

/-! Index the second mixture before selecting an event. Saturating
the join of the first family gives exactly the join of the actual
translated entries. This permits generic readback of individual hits. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {A B S z F G I U E W K u v : M.Domain}

variable {N O J H L C Y : M.Domain}

section
variable (M : Structure.{u})
set_predicate Follow_d / follow_m (f g h) in M :=
  ⟪∀ a x, entry_sat_l(a,x,h) ↔ ∃ t, entry_sat_l(a,t,f) ∧ entry_sat_l(t,x,g)⟫
end

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Post_d / post_m (A B c h) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,A,B) ∧ ∃ f g,
    kpair_sat_l(c,f,g) ∧ follow_sat_l(f,g,h)⟫

set_predicate Saturation_d / saturation_m (A B F G H) in M using I₀ :=
  ⟪(∀ h ∈ H, Formula.satisfies_isFunctionFromTo_iff(h,A,B) ∧
      ∃ f ∈ F, ∃ g ∈ G, follow_sat_l(f,g,h)) ∧
    ∀ f ∈ F, ∀ g ∈ G, ∃ h ∈ H, follow_sat_l(f,g,h)⟫
end

theoremₛ saturate (hw : M.IsOmega w) (act : Action_d pairs B S G U)
    (family : LocalFamily_d pairs A R B S z U F)
    (sf : M.CardinalLessOrEqual pairs F w) (sg : M.CardinalLessOrEqual pairs G w) :
    ∃ H, M.CardinalLessOrEqual pairs H w ∧ Saturation_d pairs A B F G H := by
  obtainₛ D,prod := ⟪F × G⟫ using pairs
  have small := ZF.countable_product_l pairs zf hw sf sg prod
  obtainₛ P,space := ⟪A ⟶ B⟫ using pairs
  let η := ((Definable.nilEnv w).push A).push B
  let φ : BinarySchema 2 := {
    code := closedₛ post_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read c h : φ.denote η c h ↔ Post_d pairs A B c h :=
    readₛ post_sat_l pairs Z.1 ((η.push c).push h) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨K,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := D) (Y := P) (by
    intro c hc
    obtain_dep ⟨f,hf,g,hg,key⟩ := (prod c).mp hc
    have ff := (family.2.1 f hf).1
    have fg := (act.1 g hg).1.1.1
    obtainₛ h,fh,graph := ⟪a ∈ A ↦ x ∈ B | ∃ t, entry_sat_l(a,t,f) ∧ entry_sat_l(t,x,g)⟫ using pairs
    case total =>
      intro a ha
      obtain_dep ⟨t,ht,at'⟩ := ff.2.2 a ha
      obtain_dep ⟨x,_,tx⟩ := fg.2.2 t ht
      exact ⟨x,t,at',tx⟩
    case unique =>
      rintro a _ x y ⟨t,at',tx⟩ ⟨v,av,vy⟩
      exact fg.1.2 t x y tx ((ff.1.2 a v t av at') ▸ vy)
    case bound => exact fun _ _ _ ⟨_,_,tx⟩ => fg.output_mem_of_pairMember tx
    refine ⟨h,(space h).mpr fh,(read c h).mpr ⟨fh,f,g,key,?_⟩⟩
    intro a x
    exact (graph a x).trans ⟨And.right,fun ⟨t,at',tx⟩ =>
      ⟨ff.input_mem_of_pairMember at',t,at',tx⟩⟩)
  obtainₛ H,ran := ⟪ranₛ(K)⟫
  refine ⟨H,small_range Z (hw.isOrdinal kp) small fn.1 fn.2.1 ran,?_,?_⟩
  · intro h hh
    obtain_dep ⟨c,ch⟩ := (ran h).mp hh
    obtain_dep ⟨fh,f,g,key,follow⟩ := (read c h).mp (law c h ch)
    obtain_dep ⟨u,hu,v,hv,pair⟩ := (prod c).mp (fn.input_mem_of_pairMember ch)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key pair
    exact ⟨fh,f,hu,g,hv,follow⟩
  intro f hf g hg
  obtain_dep ⟨c,key⟩ := (pairs).total f g
  obtain_dep ⟨h,_,ch⟩ := fn.2.2 c ((prod c).mpr ⟨f,hf,g,hg,key⟩)
  obtain_dep ⟨_,u,v,pair,follow⟩ := (read c h).mp (law c h ch)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key pair
  exact ⟨h,(ran h).mpr ⟨c,ch⟩,follow⟩

theoremₛ saturated_join (right : BooleanZF.Cba_d pairs B S z)
    (act : Action_d pairs B S G U) (family : LocalFamily_d pairs A R B S z U F)
    (sat : Saturation_d pairs A B F G H)
    (first : Join_d pairs B S F a b) (mix : Mixed_d pairs A R B S G U a b p) :
    Join_d pairs B S H a p := by
  obtain_dep ⟨D,vals,sup⟩ := first
  obtain_dep ⟨L,orbit,top⟩ := mix.2.2.1
  obtainₛ C,cut := ⟪x ∈ B | ∃ h ∈ H, entry_sat_l(a,x,h)⟫
  have read x : M.mem x C ↔ ∃ h, M.mem h H ∧ ent a x h := by
    apply (cut x).trans
    exact ⟨And.right,fun ⟨h,hh,ax⟩ => ⟨(sat.1 h hh).1.output_mem_of_pairMember ax,h,hh,ax⟩⟩
  refine ⟨C,read,top.1,?_,?_⟩
  · intro x hx
    obtain_dep ⟨h,hh,ax⟩ := (read x).mp hx
    obtain_dep ⟨_,f,hf,g,hg,follow⟩ := sat.1 h hh
    obtain_dep ⟨t,at',tx⟩ := (follow a x).mp ax
    obtain ⟨bij,mono⟩ := act.1 g hg
    obtain_dep ⟨y,hy,by'⟩ := bij.1.1.2.2 b sup.1
    have xy := (mono t b x y tx by').mp (sup.2.1 t ((vals t).mpr ⟨f,hf,at'⟩))
    exact right.order.trans x y p ((cut x).mp hx).1 hy top.1 xy
      (top.2.1 y ((orbit y).mpr ⟨g,hg,by'⟩))
  intro y hy upper
  apply top.2.2 y hy
  intro x hx
  obtain_dep ⟨g,hg,bx⟩ := (orbit x).mp hx
  obtain ⟨bij,mono⟩ := act.1 g hg
  obtain_dep ⟨v,hv,vy⟩ := bij.2 y hy
  apply (mono b v x y bx vy).mp
  apply sup.2.2 v hv
  intro t ht
  obtain_dep ⟨f,hf,at'⟩ := (vals t).mp ht
  obtain_dep ⟨h,hh,follow⟩ := sat.2 f hf g hg
  obtain_dep ⟨c,_,ac⟩ := (sat.1 h hh).1.2.2 a mix.2.1
  obtain_dep ⟨s,as',sc⟩ := (follow a c).mp ac
  have tc : ent t c g := ((family.2.1 f hf).1.1.2 a s t as' at') ▸ sc
  exact (mono t v c y tc vy).mpr (upper c ((read c).mpr ⟨h,hh,ac⟩))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Support
