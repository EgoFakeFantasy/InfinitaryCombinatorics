import Formalizations.CHBracket.ProductCardinal

/-!
# A model with a full-spectrum colouring, without ground CH

Use the product of the countably closed collapse and the finite
edge-colouring forcing. The size and inclusion hypotheses are taken
at the same condition before the fresh edge argument is applied.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace ProductModel
open Easton

def largeSet (A : Name B) : B :=
  (⨅ x, Name.mem x A ⇨ Name.mem x (family vertices)) ⊓
    sameSize (ordName (ℵ₁ : Cardinal).ord) A

theorem large_iff (U : Point B) (A : Name B) :
    U.holds (largeSet A) ↔ U.model.MemberSubset (U.proj A) (U.proj (family vertices)) ∧
      U.model.Equinumerous U.pairs (U.proj (ordName (ℵ₁ : Cardinal).ord)) (U.proj A) := by
  rw [largeSet,U.inf,← U.subset,sameSize_read _ _ U]
  rfl

theorem uncountable (p : Closed × Q) (A : Name B) (h : cone p ≤ largeSet A) :
    ¬ (possible p (fun i => Name.mem (vertices i) A)).Countable := by
  intro small
  obtain ⟨U,hp⟩ := Point.exists_point (cone_pos p)
  obtain ⟨sub,_,bij⟩ := (large_iff U A).mp (U.mono hp h)
  obtain ⟨_,count⟩ := in_countable U vertices A sub _ small (cone p) hp (fun _ l => l)
  exact (U.first_of_no_enum Easton.continuum.1).2.1
    (ZF.exists_compositionInjection (ZFC.models_zf_l U.models_zfc) U.pairs bij.1 count)

theorem full (A : Name B) : largeSet A ≤ ⨅ n : ℕ, occurrence relation A (num n) := by
  refine le_iInf fun n => order_on_cones fun p h => cone_le_of_dense fun r k => ?_
  obtain ⟨s,l,i,j,ne,e⟩ := cross_edge r (fun i => Name.mem (vertices i) A)
    (fun q u => uncountable (q,r.2) A
      ((cone_mono (show (q,r.2) ≤ p from (show (q,r.2) ≤ r from ⟨u,le_rfl⟩).trans k)).trans h)) n
  exact ⟨s,l,e.trans (hit_le (separated_ord _) paint A n i j ne)⟩

theorem rainbow (U : Point B) :
    Rainbow_d U.pairs (U.proj naturals) (U.proj (ordName (ℵ₁ : Cardinal).ord))
      (U.proj (ordName κ₀.ord)) := by
  rw [ord_family κ₀.ord]
  refine ⟨U.proj relation,paints (separated_ord _) paint total sym exclusive U,?_⟩
  intro X sub eq
  obtain ⟨A,rfl⟩ := U.onto X
  exact (all_hits relation A U).mp (U.mono ((large_iff U A).mpr ⟨sub,eq⟩) (full A))

theorem truth : sentence B allColors = ⊤ := by
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨P,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  have card := U.long_continuum (aleph0_lt_aleph_one.trans big) Easton.continuum hp
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (existsStrong_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,_,P,⟨U.omega_name,U.first_of_no_enum Easton.continuum.1,next U card.1,hp,card⟩,rainbow U⟩

theorem consistent : Consistent (YesMetaZFC.SetTheory.Theory.insert allColors ZFC) :=
  zfc_consistent_insert (truth.trans_ne top_ne_bot)

end ProductModel

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
