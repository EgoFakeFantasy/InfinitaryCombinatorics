import MadBlockIteration
import MadBlockGround
import MillerTightMadForced

/-! Existence under CH and preservation of the same tight MAD family at every stage. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mad.Blocks
variable {w κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Family_d / family_m (w A) in M using I :=
  ⟪¬ Formula.satisfies_cardinalLessOrEqual_iff(A,w) ∧ protected_sat_l(w,A) ∧
    oneHit_sat_l(w,A) ∧ Values.tightMad_sat_l(w,A)⟫

set_predicate UnderCH_d / underCH_m () bound in M using I :=
  ⟪∀ w k P, Formula.satisfies_isOmega_iff(w) → hartogs_sat_l(k,w) →
    Formula.satisfies_isPowerSet_iff(P,w) → Formula.satisfies_isCardinalOf_iff(k,P) →
    ∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,k) ∧ Family_d(w,A)⟫
end

noncomputable def underCH : Sentence := ⟨underCH_m,underCH_m_freeClosed⟩

theoremₛ derives_ch : Derives ZFC underCH := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (underCH_sat_l (pairing z) z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr
  intro w k P hw one power ch
  obtain_dep ⟨A,size,large,keep,mad⟩ := ground z hw one power ch
  exact ⟨A,size,large,keep,one_hit z hw large keep,mad⟩

theoremₛ from_ch (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs κ w)
    (power : M.IsPowerSetOf P w) (ch : M.IsCardinalOf pairs κ P) :
    ∃ A, M.CardinalLessOrEqual pairs A κ ∧ Family_d pairs w A := by
  have sat := FirstOrderSemantics.sound_l Z derives_ch
  rw [Structure.satisfiesSentence_iff] at sat
  exact (underCH_sat_l pairs Z.1 (Definable.nilEnv w)).mp (sat (fun _ => w)) w κ P hw one power ch

def Family (N : Structure.{u}) (C : N.Models ZFC) : N.Domain → N.Domain → Prop :=
  Family_d (pairing C)

noncomputable def familySchema : BinarySchema 0 := { code := closedₛ family_m (.bound 1) .newest }

theoremₛ reads (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2) :
    Formula.satisfies η familySchema.code.erase ↔ Family N C (η.bound 1) (η.bound 0) :=
  family_sat_l (pairing C) C.1 η (.bound 1) .newest

/-- Proper covering keeps the checked family uncountable. The gap
property is the part that handles arbitrary new positive rows. -/
theoremₛ all_rows (θ : UnarySchema 2) (spec : Definable.IsCCC.{u} θ)
    (keep : CheckedLaw.Step.{u} θ Property) : CheckedLaw.AllRows.{u} θ Family := by
  intro N z w A b δ F K i D V U hw fam it hd hv gen
  obtain ⟨large,test,_,mad,_⟩ := fam
  have st := it.1.stages i D V hd hv
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward p b hp st.base (st.top p (gen.proper p hp).1)
  have pr := ccc_proper_l st.order z hw (Definable.chain z θ spec hw it i D V hd hv)
  obtain_dep ⟨k,hk⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l z) (pairing z) w
  obtain_dep ⟨ez,e,chk,all,inj,nat,_,countOld,_,_⟩ :=
    proper_extension_l st.order z gen hw pr gb hk
  have still := (checked_iff z st.base ez e chk).mp
    (iteration θ spec keep N z hw test it hd hv gen)
  have big := fun h => large ((countOld A).mp h)
  refine ⟨ez,e,chk,big,still,one_hit ez nat big still,maximal ez nat big still ?_ ?_ ?_⟩
  · obtain_dep ⟨f,hf⟩ := mad.1
    exact ⟨e f,image_injection_l e inj all hf⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := (all A a).mp ha
    exact (infinite_iff e inj all).mpr (mad.2.1 x hx)
  intro a ha c hc meet
  obtain ⟨x,hx,rfl⟩ := (all A a).mp ha
  obtain ⟨y,hy,rfl⟩ := (all A c).mp hc
  have mem {x y} : e x ∈ e y ↔ N.mem x y := image_member_l e inj all
  apply congrArg e
  apply mad.2.2.1 x hx y hy
  intro n hn
  obtain_dep ⟨v,vx,vy,nv⟩ := meet (e n) (mem.mpr hn)
  obtain ⟨t,tx,rfl⟩ := (all x v).mp vx
  exact ⟨t,tx,mem.mp vy,mem.mp nv⟩

end Mad.Blocks

end InfinitaryCombinatorics.CountableSupport
