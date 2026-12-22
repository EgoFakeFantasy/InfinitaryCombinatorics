import Formalizations.UniversalNull.Cylinder

/-! The image is a complete subalgebra, with the precise fibre test. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {C H J Q K S A B L E F U Y W z : M.Domain}

theoremₛ complete_image (src : BooleanZF.Cba_d pairs K S z)
    (tgt : BooleanZF.Cba_d pairs A R z) (hom : BooleanZF.Cbh_d pairs K S z A R z F)
    (image : ∀ x, M.mem x Y ↔ ∃ a, ent a x F) : Old_d pairs A R z Y := by
  have input := fun {a x} (ax : ent a x F) => hom.function.input_mem_of_pairMember ax
  have sub : M.MemberSubset Y A := by
    intro x hx
    obtain_dep ⟨a,ax⟩ := (image x).mp hx
    exact hom.function.output_mem_of_pairMember ax
  refine ⟨sub,?_,?_,?_⟩
  · intro E ey x sup
    obtainₛ L,cut := ⟪a ∈ K | ∃ d ∈ E, entry_sat_l(a,d,F)⟫
    have lk : M.MemberSubset L K := fun a ha => ((cut a).mp ha).1
    obtain_dep ⟨a,sa⟩ := src.sup L lk
    obtain_dep ⟨y,hy,ay⟩ := hom.function.2.2 a sa.1
    obtain ⟨upper,least⟩ := hom.sup L a y lk sa ay
    have xy := sup.2.2 y hy fun d hd => by
      obtain_dep ⟨b,bd⟩ := (image d).mp (ey d hd)
      exact upper b d ((cut b).mpr ⟨input bd,d,hd,bd⟩) bd
    have yx := least x sup.1 fun b d hb bd => by
      obtain_dep ⟨_,e,he,be⟩ := (cut b).mp hb
      exact (hom.function.1.2 b e d be bd) ▸ sup.2.1 e he
    exact (image x).mpr ⟨a,(tgt.order.antisymm y x hy sup.1 yx xy) ▸ ay⟩
  · intro x hx y hy d meet
    obtain_dep ⟨a,ax⟩ := (image x).mp hx
    obtain_dep ⟨b,by'⟩ := (image y).mp hy
    obtain_dep ⟨m,cut⟩ := src.meet a b (input ax) (input by')
    obtain_dep ⟨t,_,mt⟩ := hom.function.2.2 m cut.1
    have eq := (hom.meet a b m x y t ax by' mt cut).unique_l pairs tgt.order meet
    exact (image d).mpr ⟨m,eq ▸ mt⟩
  intro x hx n neg
  obtain_dep ⟨a,ax⟩ := (image x).mp hx
  obtain_dep ⟨b,comp⟩ := src.imp a z (input ax) src.bot_mem
  obtain_dep ⟨t,_,bt⟩ := hom.function.2.2 b comp.1
  have eq := (hom.neg a b x t ax bt comp).unique_l pairs tgt.order neg
  exact (image n).mpr ⟨b,eq ▸ bt⟩

section
variable (I : kpair_convention_l.Interpretation M)
set_predicate Embedding_d / embedding_m (C f K S z A R F Y) in M using I :=
  ⟪BooleanZF.cbh_sat_l(K,S,z,A,R,z,F) ∧
    (∀ U W, entry_sat_l(U,W,F) ↔ U ∈ K ∧ rpull_sat_l(C,C,f,U,W)) ∧
    (∀ U V W, entry_sat_l(U,W,F) → entry_sat_l(V,W,F) → Formula.satisfies_extensionalEq_iff_eq(U,V)) ∧
    (∀ W, W ∈ Y ↔ ∃ U, entry_sat_l(U,W,F)) ∧
    (∀ W, W ∈ Y ↔ W ∈ A ∧ saturated_sat_l(f,W)) ∧ old_sat_l(A,R,z,Y)⟫

set_predicate Cylinder_d / cylinder_m () bound in M using I :=
  ⟪∀ C H D V f K S z A R, cond_order_sat_l(C,H,C) → cond_order_sat_l(D,V,D) →
    projection_sat_l(C,H,D,V,f) → regular_sat_l(D,V,K,S,z) → regular_sat_l(C,H,A,R,z) →
    BooleanZF.cba_sat_l(K,S,z) → BooleanZF.cba_sat_l(A,R,z) →
    ∃ F Y, Embedding_d(C,f,K,S,z,A,R,F,Y)⟫
end

theoremₛ cylinder_in_model : Cylinder_d pairs := by
  intro C H D V f K S z A R O L₀ pr small big src tgt
  obtain_dep ⟨F,hom,graph,inj⟩ := complete_pull Z pr O L₀ small big src tgt
  obtainₛ Y,cut := ⟪W ∈ A | saturated_sat_l(f,W)⟫
  have image W : M.mem W Y ↔ ∃ U, ent U W F := by
    constructor
    · intro hw
      obtain ⟨wa,sat⟩ := (cut W).mp hw
      obtain_dep ⟨U,hu,pull⟩ := descend_regular Z pr ((big.1 W).mp wa) sat
      exact ⟨U,(graph U W).mpr ⟨(small.1 U).mpr hu,pull⟩⟩
    rintro ⟨U,uw⟩
    have pull := ((graph U W).mp uw).2
    exact (cut W).mpr ⟨hom.function.output_mem_of_pairMember uw,fun _ _ _ cp dp cw =>
      (read_pull Z pr pull dp).mpr ((read_pull Z pr pull cp).mp cw)⟩
  exact ⟨F,Y,hom,graph,inj,image,cut,complete_image Z src tgt hom image⟩

def cylinder : Sentence := ⟨cylinder_m,cylinder_m_freeClosed⟩

theoremₛ derives_cylinder : Derives ZFC cylinder := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (cylinder_sat_l J z.1 (ZFC.models_zf_l z) (⟨Fin.elim0,f⟩ : Env N 0)).mpr
    (cylinder_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
