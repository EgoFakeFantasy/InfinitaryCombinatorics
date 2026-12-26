import Formalizations.CHBracket.ObjectChoice

/-!
# The positive partition relation at every Boolean point

The hypothesis on the algebra only refers to ground-indexed
partitions. The conclusion ranges over all internal edge relations.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

variable {B : Type} [CompleteBooleanAlgebra B] {I : Type}

theorem no_rainbow (a : I → Name B) (sep : Separated a)
    (br : BooleanBracket I B) (U : Point B) :
    ¬ Rainbow_d U.pairs (U.proj naturals) (U.proj (ordName (ℵ₁ : Cardinal).ord))
        (U.proj (family a)) := by
  rintro ⟨R,paint,all⟩
  obtain ⟨R,rfl⟩ := U.onto R
  let b := (⨅ i, ⨅ j, colorAt R (a i) (a j)) ⊓ testsAll R (family a)
  have hb : U.holds b := (U.inf _ _).mpr
    ⟨(paint_read a R U).mpr paint,(tests_read R _ U).mpr all⟩
  obtain ⟨d,db,nz,w,n,avoid⟩ := br (completeColor a R b inf_le_left) b
    (fun e => U.bot (e ▸ hb))
  refine missed a w (R := R) (n := n) nz db avoid fun V hd => ?_
  exact (tests_read R _ V).mp (V.mono hd (db.trans inf_le_right)) _
    (picked_sub a w V) (picked_size a w sep V) _ (V.num_mem n)

def NextValue (B : Type) [CompleteBooleanAlgebra B] (κ : Cardinal.{0}) :=
  ∀ U : Point B, U.model.IsCardinal U.pairs (U.proj (ordName κ.ord)) →
    NextCard_d U.pairs (U.proj (ordName (ℵ₁ : Cardinal).ord)) (U.proj (ordName κ.ord))

theorem missing_top {κ : Cardinal.{0}} (big : ℵ₁ < κ)
    (cont : LongContinuumValue B κ) (next : NextValue B κ)
    (br : BooleanBracket κ.ord.ToType B) : sentence B missing = ⊤ := by
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨P,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  have card := U.long_continuum (aleph0_lt_aleph_one.trans big) cont hp
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (noStrong_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
  refine ⟨_,_,_,P,⟨U.omega_name,U.first_of_no_enum cont.1,next U card.1,hp,card⟩,?_⟩
  rw [ord_family κ.ord]
  exact no_rainbow _ (separated_ord _) br U

theorem missing_consistent [Nontrivial B] {κ : Cardinal.{0}} (big : ℵ₁ < κ)
    (cont : LongContinuumValue B κ) (next : NextValue B κ)
    (br : BooleanBracket κ.ord.ToType B) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert missing ZFC) :=
  zfc_consistent_insert ((missing_top big cont next br).trans_ne top_ne_bot)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
