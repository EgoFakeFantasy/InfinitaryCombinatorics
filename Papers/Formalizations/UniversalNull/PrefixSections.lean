import Formalizations.UniversalNull.PrefixGroup
import CantorUnion

/-! An arbitrary subset of the keyed space is null if every key
section is null. Split a section into pieces indexed by full words. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

variable (M : Structure.{u}) in
set_predicate KeySection_d / keySection_m (P Y k A) in M :=
  ⟪∀ x, x ∈ A ↔ x ∈ P ∧ entry_sat_l(k,x,Y)⟫

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate KeyNull_d / keyNull_m (w P X Y) in M using K₀ :=
  ⟪Y ⊆ X ∧ ∀ k ∈ w, ∀ A, keySection_sat_l(P,Y,k,A) → CantorMass.null_sat_l(w,P,A)⟫

theoremₛ null_partition (hw : M.IsOmega w) (power : pow P w)
    (hN : M.mem N w)
    (each : ∀ a, M.mem a P → M.MemberSubset a N →
      ∀ B, (∀ x, M.mem x B ↔ M.mem x A ∧ CantorMass.Agree_d M N a x) → Null_d pairs w P B) :
    Null_d pairs w P A := by
  obtainₛ W,pw := ⟪𝒫(N)⟫
  obtainₛ Q,pq := ⟪𝒫(A)⟫
  obtainₛ f,fn,read := ⟪a ∈ W ↦ B ∈ Q | ∀ x, x ∈ B ↔ x ∈ A ∧ CantorMass.agree_sat_l(N,a,x)⟫ using pairs
  case total =>
    intro a _
    obtainₛ B,cut := ⟪x ∈ A | CantorMass.agree_sat_l(N,a,x)⟫
    exact ⟨B,cut⟩
  case unique => exact fun _ _ B C p q => Z.1.eq_of_same_members B C (fun x => (p x).trans (q x).symm)
  case bound => exact fun _ B _ p => (pq B).mpr (fun x h => ((p x).mp h).1)
  obtainₛ I,ran := ⟪ranₛ(f)⟫
  obtain_dep ⟨m,hm,le⟩ := small_words Z hw hN pw
  have count := CantorMass.trans Z (family_size Z fn ran) (CantorMass.trans Z le
    (CantorMass.inc Z ((hw.isOrdinal kp).transitive.memberSubset hm)))
  apply countable_union Z hw power count
  · intro B hb
    obtain_dep ⟨a,ab⟩ := (ran B).mp hb
    obtain ⟨ha,cut⟩ := (read a B).mp ab
    have an := (pw a).mp ha
    exact each a ((power a).mpr (fun i h => (hw.isOrdinal kp).transitive N hN i (an i h))) an B cut
  intro x hx
  obtain_dep ⟨a,_,an,_,_,pa⟩ := decompose Z N x
  obtain_dep ⟨B,_,ab⟩ := fn.2.2 a ((pw a).mpr an)
  exact ⟨B,(ran B).mpr ⟨a,ab⟩,(((read a B).mp ab).2 x).mpr ⟨hx,patch_on pa⟩⟩

theoremₛ pull_key_null (hw : M.IsOmega w) (power : pow P w)
    (prod : M.IsCartesianProduct pairs X w P) (hN : M.mem N w)
    (fp : Pieces_d pairs w P X N f) (sub : M.MemberSubset Y X) (small : KeyNull_d pairs w P X U)
    (pull : ∀ k x l y, Point_d M f k x l y → (ent k x Y ↔ ent l y U)) :
    KeyNull_d pairs w P X Y := by
  refine ⟨sub,?_⟩
  intro k hk A sec
  by_cases kn : M.mem k N
  · apply null_partition Z hw power hN
    intro a ha _ B cut
    obtain_dep ⟨l,hl,y,_,ay⟩ := point_at Z prod fp hk ha
    obtain_dep ⟨i,hi,j,hj,_,rule⟩ := (fp.2 k a l y ay).2 kn
    have wo := hw.isOrdinal kp
    obtain_dep ⟨C,D,g,src,tgt,_,graph,law⟩ := replacement_in_model Z w P i j a y hw power
      (wo.transitive N hN i hi) (wo.transitive N hN j hj)
    have bc : M.MemberSubset B C := by
      intro x hx
      obtain ⟨xa,eq⟩ := (cut x).mp hx
      exact (src x).mpr ⟨((sec x).mp xa).1,trim ((wo.mem hN).transitive.memberSubset hi) eq⟩
    obtain_dep ⟨E,_,im,_,_,equiv,_⟩ := law B bc
    obtainₛ H,sec' := ⟪v ∈ P | entry_sat_l(l,v,U)⟫
    apply equiv.mpr
    apply CantorMass.null_sub Z (small.2 l hl H sec')
    intro v hv
    obtain_dep ⟨x,hx,xv⟩ := (im v).mp hv
    obtain ⟨_,vd,rep⟩ := (graph x v).mp xv
    obtain ⟨xp,kx⟩ := (sec x).mp ((cut x).mp hx).1
    have vp := ((tgt v).mp vd).1
    exact (sec' v).mpr ⟨vp,(pull k x l v (rule x xp v vp rep)).mp kx⟩
  obtainₛ H,sec' := ⟪v ∈ P | entry_sat_l(k,v,U)⟫
  apply CantorMass.null_sub Z (small.2 k hk H sec')
  intro x hx
  obtain ⟨xp,kx⟩ := (sec x).mp hx
  obtain_dep ⟨l,_,y,_,xy⟩ := point_at Z prod fp hk xp
  obtain ⟨rfl,rfl⟩ := (fp.2 k x l y xy).1 (.inl kn)
  exact (sec' x).mpr ⟨xp,(pull k x k x xy).mp kx⟩

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Nonsingular_d / nonsingular_m () bound in M using K₀ :=
  ⟪∀ w P X F, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isCartesianProduct_iff(X,w,P) → family_sat_l(w,P,X,F) →
    ∀ f ∈ F, ∀ Y U, Y ⊆ X → U ⊆ X →
      (∀ k x l y, point_sat_l(f,k,x,l,y) → (entry_sat_l(k,x,Y) ↔ entry_sat_l(l,y,U))) →
      (keyNull_sat_l(w,P,X,Y) ↔ keyNull_sat_l(w,P,X,U))⟫

theoremₛ nonsingular_in_model : Nonsingular_d pairs := by
  intro w P X F hw power prod fam f hf Y U yx ux pull
  obtain_dep ⟨N,hN,fp⟩ := (fam f).mp hf
  obtain_dep ⟨g,gp,inv⟩ := reverse_pieces Z fp
  exact ⟨fun h => pull_key_null Z hw power prod hN gp ux h
    (fun k x l y xy => (pull l y k x ((inv k x l y).mp xy)).symm),
    fun h => pull_key_null Z hw power prod hN fp yx h pull⟩

def nonsingular : Sentence := ⟨nonsingular_m,nonsingular_m_freeClosed⟩

theoremₛ derives_nonsingular : Derives ZFC nonsingular := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (nonsingular_sat_l I₀ z.1
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (nonsingular_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
