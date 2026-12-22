import Formalizations.UniversalNull.Support
import Formalizations.UniversalNull.Rectangles

/-! Projection onto a fixed algebra, with exact lifting in the positive parts.
This connects the orbit argument to the hypotheses for relative products. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {B S z G U x y e u p t m H R A T f : M.Domain}

section
variable (M : Structure.{u})
set_predicate Ceiling_d / ceiling_m (S U e p) in M :=
  ⟪p ∈ U ∧ ∀ v ∈ U, entry_sat_l(p,v,S) ↔ entry_sat_l(e,v,S)⟫

set_predicate PositivePart_d / positivePart_m (B S z H R) in M :=
  ⟪(∀ x, x ∈ H ↔ x ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,z)) ∧
    ∀ x y, entry_sat_l(x,y,R) ↔ x ∈ H ∧ y ∈ H ∧ entry_sat_l(x,y,S)⟫
end

include Z in
theoremₛ positive_part (B S z : M.Domain) :
    ∃ H R, PositivePart_d M B S z H R := by
  obtainₛ H,cut := ⟪x ∈ B | ¬ x = z⟫
  obtainₛ R,graph,read := ⟪x,y ∈ H | entry_sat_l(x,y,S)⟫ using pairs
  exact ⟨H,R,cut,read⟩

theoremₛ part_order (alg : BooleanZF.Cba_d pairs B S z) (sub : M.MemberSubset U B)
    (part : PositivePart_d M U S z A T) : Cond_order_d M A T A := by
  have mem x (hx : M.mem x A) := sub x ((part.1 x).mp hx).1
  refine ⟨fun x hx => (part.2 x x).mpr ⟨hx,hx,alg.order.refl x (mem x hx)⟩,?_,?_⟩
  · intro x y t hx hy ht xy yt
    exact (part.2 x t).mpr ⟨hx,ht,alg.order.trans x y t (mem x hx) (mem y hy) (mem t ht)
      ((part.2 x y).mp xy).2.2 ((part.2 y t).mp yt).2.2⟩
  intro x _ bad
  exact (KP.mem_irrefl_d (ZF.modelsKP zf) A ((part.2 x A).mp bad).2.1).elim

theoremₛ above (alg : BooleanZF.Cba_d pairs B S z) (act : Action_d pairs B S G U)
    (h : Ceiling_d M S U e p) : ent e p S :=
  (h.2 p h.1).mp (alg.order.refl p ((act.2.2.2.2 p).mp h.1).1)

theoremₛ unique_ceiling (alg : BooleanZF.Cba_d pairs B S z) (act : Action_d pairs B S G U)
    (left : Ceiling_d M S U e p) (right : Ceiling_d M S U e t) : p = t :=
  alg.order.antisymm p t ((act.2.2.2.2 p).mp left.1).1 ((act.2.2.2.2 t).mp right.1).1
    ((left.2 t right.1).mpr (above Z alg act right))
    ((right.2 p left.1).mpr (above Z alg act left))

/-- If u is fixed below the projection of e, then e ∧ u projects to u.
For a fixed upper bound v, each translate of e is below u ⇒ v. -/
theoremₛ restrict_fixed (alg : BooleanZF.Cba_d pairs B S z) (act : Action_d pairs B S G U)
    (he : M.mem e B) (h : Ceiling_d M S U e p)
    (hu : M.mem u U) (up : ent u p S) (meet : BooleanZF.Meet_d pairs B S e u m) :
    Ceiling_d M S U m u := by
  obtain ⟨ub,fu⟩ := (act.2.2.2.2 u).mp hu
  obtain_dep ⟨r,hr,⟨D,read,sup⟩,least⟩ := orbit_projection Z alg act he
  have eq := unique_ceiling Z alg act h (t := r) ⟨hr,least⟩
  subst r
  refine ⟨hu,?_⟩
  intro v hv
  obtain ⟨vb,fv⟩ := (act.2.2.2.2 v).mp hv
  refine ⟨fun uv => alg.order.trans m u v meet.1 ub vb
    (BooleanZF.meet_bounds_d pairs alg.order meet).2 uv,?_⟩
  intro mv
  obtain_dep ⟨c,imp⟩ := alg.imp u v ub vb
  have pc : ent p c S := by
    apply sup.2.2 c imp.1
    intro x hx
    obtain_dep ⟨g,hg,ex⟩ := (read x).mp hx
    obtain ⟨bij,move⟩ := act.1 g hg
    apply (imp.2 x (bij.1.1.output_mem_of_pairMember ex)).mpr
    intro d md
    obtain_dep ⟨y,hy,yd⟩ := bij.2 d md.1
    obtain ⟨dx,du⟩ := BooleanZF.meet_bounds_d pairs alg.order md
    have ym := (meet.2 y hy).mpr
      ⟨(move y e d x yd ex).mpr dx,(move y u d u yd (fu g hg)).mpr du⟩
    exact (move y v d v yd (fv g hg)).mp (alg.order.trans y m v hy meet.1 vb ym mv)
  have uc := alg.order.trans u p c ub sup.1 imp.1 up pc
  exact (imp.2 u ub).mp uc u ⟨ub,fun _ _ => ⟨fun e => ⟨e,e⟩,And.left⟩⟩

theoremₛ fixed_projection (alg : BooleanZF.Cba_d pairs B S z) (act : Action_d pairs B S G U)
    (src : PositivePart_d M B S z H R) (tgt : PositivePart_d M U S z A T) :
    ∃ f, Projection_d pairs H R A T f ∧ ∀ e p, ent e p f ↔ M.mem e H ∧ Ceiling_d M S U e p := by
  have sub u (hu : M.mem u U) := ((act.2.2.2.2 u).mp hu).1
  obtainₛ f,fn,read := ⟪e ∈ H ↦ p ∈ A | ceiling_sat_l(S,U,e,p)⟫ using pairs
  case total =>
    intro e he
    obtain_dep ⟨p,hp,_,least⟩ := orbit_projection Z alg act ((src.1 e).mp he).1
    exact ⟨p,hp,least⟩
  case unique => exact fun _ _ _ _ => unique_ceiling Z alg act
  case bound =>
    intro e p he h
    have eb := ((src.1 e).mp he).1
    refine (tgt.1 p).mpr ⟨h.1,?_⟩
    intro eq
    subst p
    exact ((src.1 e).mp he).2 (alg.order.antisymm e z eb alg.bot_mem
      (above Z alg act h) (alg.bot_le e eb))
  refine ⟨f,⟨fn,?_,?_,?_⟩,read⟩
  · intro p hp
    obtain ⟨pu,ne⟩ := (tgt.1 p).mp hp
    have ph := (src.1 p).mpr ⟨sub p pu,ne⟩
    exact ⟨p,ph,(read p p).mpr ⟨ph,pu,fun _ _ => Iff.rfl⟩⟩
  · intro e d p t ep dt ed
    obtain ⟨he,h⟩ := (read e p).mp ep
    obtain ⟨hd,k⟩ := (read d t).mp dt
    exact (tgt.2 p t).mpr ⟨fn.output_mem_of_pairMember ep,fn.output_mem_of_pairMember dt,
      (h.2 t k.1).mpr (alg.order.trans e d t ((src.1 e).mp he).1 ((src.1 d).mp hd).1
        (sub t k.1) ((src.2 e d).mp ed).2.2 (above Z alg act k))⟩
  intro e p ep u hu up
  obtain ⟨he,h⟩ := (read e p).mp ep
  obtain ⟨uu,ne⟩ := (tgt.1 u).mp hu
  have eb := ((src.1 e).mp he).1
  obtain_dep ⟨m,meet⟩ := alg.meet e u eb (sub u uu)
  have cut := restrict_fixed Z alg act eb h uu ((tgt.2 u p).mp up).2.2 meet
  have pos : m ≠ z := by
    intro eq
    have zu : M.mem z U := by
      apply (act.2.2.2.2 z).mpr
      refine ⟨alg.bot_mem,?_⟩
      intro g hg
      obtain ⟨bij,move⟩ := act.1 g hg
      obtain_dep ⟨t,ht,zt⟩ := bij.1.1.2.2 z alg.bot_mem
      obtain_dep ⟨y,hy,yz⟩ := bij.2 z alg.bot_mem
      have tz := (move z y t z zt yz).mp (alg.bot_le y hy)
      have same := alg.order.antisymm t z ht alg.bot_mem tz (alg.bot_le t ht)
      exact same ▸ zt
    have uz := (cut.2 z zu).mpr (eq.symm ▸ alg.order.refl z alg.bot_mem : ent m z S)
    exact ne (alg.order.antisymm u z (sub u uu) alg.bot_mem uz (alg.bot_le u (sub u uu)))
  have hm := (src.1 m).mpr ⟨meet.1,pos⟩
  exact ⟨m,hm,(src.2 m e).mpr ⟨hm,he,(BooleanZF.meet_bounds_d pairs alg.order meet).1⟩,
    (read m u).mpr ⟨hm,cut⟩⟩


section
variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M)

set_predicate FixedProjection_d / fixedProjection_m () bound in M using I, hE :=
  ⟪∀ B S z G U, BooleanZF.cba_sat_l(B,S,z) → action_sat_l(B,S,G,U) →
    ∃ H R A T f, positivePart_sat_l(B,S,z,H,R) ∧ positivePart_sat_l(U,S,z,A,T) ∧
    cond_order_sat_l(H,R,H) ∧ cond_order_sat_l(A,T,A) ∧
    projection_sat_l(H,R,A,T,f) ∧
    (∀ e p, entry_sat_l(e,p,f) ↔ e ∈ H ∧ ceiling_sat_l(S,U,e,p)) ∧
    ∀ e p, entry_sat_l(e,p,f) → ∃ D,
      (∀ x, x ∈ D ↔ moves_sat_l(G,e,x)) ∧ BooleanZF.bsup_sat_l(B,S,D,p)⟫
end

theoremₛ build_projection : FixedProjection_d pairs := by
  intro B S z G U alg act
  obtain_dep ⟨H,R,src⟩ := positive_part Z B S z
  obtain_dep ⟨A,T,tgt⟩ := positive_part Z U S z
  obtain_dep ⟨f,proj,read⟩ := fixed_projection Z alg act src tgt
  refine ⟨H,R,A,T,f,src,tgt,part_order Z alg (fun _ h => h) src,
    part_order Z alg (fun u hu => ((act.2.2.2.2 u).mp hu).1) tgt,proj,read,?_⟩
  intro e p ep
  obtain ⟨he,h⟩ := (read e p).mp ep
  obtain_dep ⟨t,ht,orb,least⟩ := orbit_projection Z alg act ((src.1 e).mp he).1
  have eq := unique_ceiling Z alg act h (t := t) ⟨ht,least⟩
  subst t
  exact orb

def fixedProjection : Sentence := ⟨fixedProjection_m,fixedProjection_m_freeClosed⟩

theoremₛ derives_fixedProjection : Derives ZFC fixedProjection := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (fixedProjection_sat_l I z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (build_projection z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
