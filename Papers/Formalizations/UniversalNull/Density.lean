import Formalizations.UniversalNull.Fixed

/-! The last step of local density. The old events may come from
different stages. In the product case the second factor stays fixed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M

section
variable (I : kpair_convention_l.Interpretation M)
set_predicate Stages_d / stages_m (B S G C) in M using I :=
  ⟪∀ A ∈ C, A ⊆ B ∧ (∀ x ∈ A, ∀ y, moves_sat_l(G,x,y) → y ∈ A) ∧
    ∀ D, D ⊆ A → ∀ y, BooleanZF.bsup_sat_l(B,S,D,y) → y ∈ A⟫

set_predicate Boxes_d / boxes_m (B S z Q) in M using I :=
  ⟪Q ⊆ B ∧ ∀ p ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) →
    ∃ q ∈ Q, ∃ m, BooleanZF.meet_sat_d(B,S,p,q,m) ∧
      ¬ Formula.satisfies_extensionalEq_iff_eq(m,z)⟫

set_predicate Local_d / local_m (B S U C W Q) in M using I :=
  ⟪∀ p ∈ U, ∀ q ∈ Q, ∀ m, BooleanZF.meet_sat_d(B,S,p,q,m) →
    ∃ D, BooleanZF.bsup_sat_l(B,S,D,m) ∧ ∀ d ∈ D,
      ∃ A ∈ C, ∃ x ∈ A, ∃ v ∈ W, BooleanZF.meet_sat_d(B,S,x,v,d)⟫

set_predicate Density_d / density_m () bound in M using I :=
  ⟪∀ B S z G U C W Q, BooleanZF.cba_sat_l(B,S,z) → action_sat_l(B,S,G,U) →
    Stages_d(B,S,G,C) → W ⊆ U → Boxes_d(B,S,z,Q) → Local_d(B,S,U,C,W,Q) →
    ∀ p ∈ U, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) →
      ∃ A ∈ C, ∃ y ∈ A, y ∈ U ∧ ∃ v ∈ W, ∃ t ∈ U, BooleanZF.meet_sat_d(B,S,y,v,t) ∧
        ¬ Formula.satisfies_extensionalEq_iff_eq(t,z) ∧ entry_sat_l(t,p,S)⟫
end
variable {B S z G U C W Q x v d p y t : M.Domain}

/-- Saturating a rectangle commutes with meeting a fixed element. -/
theoremₛ orbit_meet (alg : BooleanZF.Cba_d pairs B S z) (act : Action_d pairs B S G U)
    (hx : M.mem x B) (hv : M.mem v U) (rect : BooleanZF.Meet_d pairs B S x v d) :
    ∃ y t, M.mem y U ∧ M.mem t U ∧ BooleanZF.Meet_d pairs B S y v t ∧
      (∃ D, (∀ b, M.mem b D ↔ Moves_d pairs G x b) ∧ BooleanZF.Bsup_d pairs B S D y) ∧
      ent d t S ∧ ∀ p, M.mem p U → ent d p S → ent t p S := by
  obtain_dep ⟨y,hy,⟨D,read,sup⟩,least⟩ := orbit_projection Z alg act hx
  obtain_dep ⟨t,ht,_,proj⟩ := orbit_projection Z alg act rect.1
  obtain ⟨vb,fv⟩ := (act.2.2.2.2 v).mp hv
  obtain ⟨tb,ft⟩ := (act.2.2.2.2 t).mp ht
  have dt := (proj t ht).mp (alg.order.refl t tb)
  have xy := (least y hy).mp (alg.order.refl y sup.1)
  obtain ⟨dx,dv⟩ := BooleanZF.meet_bounds_d pairs alg.order rect
  have ty := (proj y hy).mpr (alg.order.trans d x y rect.1 hx sup.1 dx xy)
  have tv := (proj v hv).mpr dv
  refine ⟨y,t,hy,ht,⟨tb,?_⟩,⟨D,read,sup⟩,dt,fun p hp => (proj p hp).mpr⟩
  intro a ha
  refine ⟨fun at' => ⟨alg.order.trans a t y ha tb sup.1 at' ty,
    alg.order.trans a t v ha tb vb at' tv⟩,?_⟩
  rintro ⟨ay,av⟩
  obtain_dep ⟨c,imp⟩ := alg.imp v t vb tb
  have yc : ent y c S := by
    apply sup.2.2 c imp.1
    intro b hb
    obtain_dep ⟨g,hg,xb⟩ := (read b).mp hb
    obtain ⟨bij,move⟩ := act.1 g hg
    apply (imp.2 b (bij.1.1.output_mem_of_pairMember xb)).mpr
    intro r meet
    obtain_dep ⟨s,hs,sr⟩ := bij.2 r meet.1
    obtain ⟨rb,rv⟩ := BooleanZF.meet_bounds_d pairs alg.order meet
    have sd := (rect.2 s hs).mpr
      ⟨(move s x r b sr xb).mpr rb,(move s v r v sr (fv g hg)).mpr rv⟩
    exact (move s t r t sr (ft g hg)).mp (alg.order.trans s d t hs rect.1 tb sd dt)
  have ac := alg.order.trans a y c ha sup.1 imp.1 ay yc
  apply (imp.2 a ha).mp ac a
  exact ⟨ha,fun b hb => ⟨fun ba => ⟨ba,alg.order.trans b a v hb ha vb ba av⟩,And.left⟩⟩

theoremₛ density_in_model : Density_d pairs := by
  intro B S z G U C W Q alg act stages fixed boxes localize p hp nz
  have pb := ((act.2.2.2.2 p).mp hp).1
  obtain_dep ⟨q,hq,m,cut,positive⟩ := boxes.2 p pb nz
  obtain_dep ⟨D,sup,pieces⟩ := localize p hp q hq m cut
  have some : ∃ d, M.mem d D ∧ ¬ ent d z S := by
    apply Classical.byContradiction
    intro none
    have mz := sup.2.2 z alg.bot_mem fun d hd =>
      Classical.byContradiction fun no => none ⟨d,hd,no⟩
    exact positive (alg.order.antisymm m z sup.1 alg.bot_mem mz (alg.bot_le m sup.1))
  obtain_dep ⟨d,hd,no⟩ := some
  obtain_dep ⟨A,hA,x,hx,v,hv,rect⟩ := pieces d hd
  obtain ⟨sub,stable,closed⟩ := stages A hA
  obtain_dep ⟨y,t,hy,ht,meet,⟨F,read,join⟩,dt,least⟩ :=
    orbit_meet Z alg act (sub x hx) (fixed v hv) rect
  have ya := closed F (fun b hb => stable x hx b ((read b).mp hb)) y join
  have dp := alg.order.trans d m p rect.1 sup.1 pb (sup.2.1 d hd)
    (BooleanZF.meet_bounds_d pairs alg.order cut).1
  exact ⟨A,hA,y,ya,hy,v,hv,t,ht,meet,fun eq => no (eq ▸ dt),least p hp dp⟩

def density : Sentence := ⟨density_m,density_m_freeClosed⟩

theoremₛ derives_density : Derives ZFC density := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (density_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (density_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
