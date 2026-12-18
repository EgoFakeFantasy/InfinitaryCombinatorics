import PromiseLinked

/-! Countable Fréchet-linked covers of ED and anti-localization forcing. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Stem.Limit
open FilterZF
variable {w X N b B A T s t m p q f g i j a k n y v u r Y F G H J L U E P S : M.Domain}
variable {C R : BinarySchema 1}

section
variable (I : kpair_convention_l.Interpretation M)

private set_predicate PieceLabel_d / pieceLabel_m (x p) in M using I :=
  ⟪∃ s m, kpair_sat_l(x,s,m) ∧ Piece_d(m,s,p)⟫

private set_predicate PieceFibre_d / pieceFibre_m (A x X) in M using I :=
  ⟪∀ p, p ∈ X ↔ p ∈ A ∧ PieceLabel_d(x,p)⟫

end

/-- The graph of the cover is internal. A condition may occur in
multiple pieces because a label only bounds the size of its side. -/
theoremₛ sigma (hw : M.IsOmega w) (pos : Order_d C R pairs w A T b)
    (pre : Preord_d M A T) (side : HighSide pairs C R w) (freeSide : FreeSide.{u} C)
    (finite : ∀ s F, Admits (M := M) C w s F → Finite_d pairs w F)
    (build : ∀ {s m U J L}, Free pairs w U → M.mem m w → Sequence pairs w s →
      Ranked pairs C w A m s J L → Guarded M R w A m s L U) :
    Frechet.Sigma_d pairs w A T := by
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨D,space,small⟩ := ZF.fseq_countable_space_l pairs zf hw refl
  obtainₛ E,prod := ⟪D × w⟫ using pairs
  have count := ZF.countable_product_l pairs zf hw small refl prod
  obtainₛ P,py := ⟪𝒫(A)⟫
  obtainₛ K,fn,law := ⟪x ∈ E ↦ X ∈ P | pieceFibre_sat_l(A,x,X)⟫ using pairs
  case total =>
    intro x _
    obtainₛ X,test := ⟪p ∈ A | pieceLabel_sat_l(x,p)⟫ using pairs
    exact ⟨X,test⟩
  case unique =>
    intro x _ B H one two
    exact Z.1.eq_of_same_members B H (fun p => (one p).trans (two p).symm)
  case bound =>
    intro x X _ test
    exact (py X).mpr (fun p hp => ((test p).mp hp).1)
  obtainₛ S,ran := ⟪ranₛ(K)⟫
  refine ⟨S,small_range Z (hw.isOrdinal kp) count fn.1 fn.2.1 ran,?_,?_⟩
  · intro p hp
    obtain_dep ⟨_,_,mem,_⟩ := pos
    obtain_dep ⟨s,F,ps,ok⟩ := ((mem p).mp hp).2
    obtain_dep ⟨m,hm,size⟩ := finite s F ok
    obtain_dep ⟨x,sm⟩ := (pairs).total s m
    obtain_dep ⟨X,_,xX⟩ := fn.2.2 x
      ((prod x).mpr ⟨s,(space s).mpr (side s F ok).1,m,hm,sm⟩)
    exact ⟨X,(ran X).mpr ⟨x,xX⟩,(((law x X).mp xX).2 p).mpr ⟨hp,s,m,sm,F,ps,size⟩⟩
  intro X hx
  obtain_dep ⟨x,xX⟩ := (ran X).mp hx
  obtain ⟨xe,test⟩ := (law x X).mp xX
  obtain_dep ⟨s,_,m,hm,sm⟩ := (prod x).mp xe
  refine linked Z hw pos pre side freeSide (s := s) hm
    (fun p hp => ((test p).mp hp).1) ?_ (fun filter => build filter hm)
  intro p hp
  obtain_dep ⟨t,l,tl,h⟩ := ((test p).mp hp).2
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M sm tl
  exact h

theoremₛ ed_sigma (hw : M.IsOmega w) (pos : Order_d natStemTest diffTest pairs w A T b)
    (pre : Preord_d M A T) : Frechet.Sigma_d pairs w A T :=
  sigma Z hw pos pre (natural_side Z hw (diff_high Z w)) natStem_free
    (fun s F ok => ((nat_read Z w s F).mp ok).2.1)
    (fun filter hm seq rows => ed_side Z hw pos filter hm seq rows)

theoremₛ anti_sigma (hw : M.IsOmega w) (pos : Order_d antiStemTest avoidTest pairs w A T b)
    (pre : Preord_d M A T) : Frechet.Sigma_d pairs w A T :=
  sigma Z hw pos pre (Stem.anti_side Z hw) antiStem_free
    (fun s F ok => ((anti_read Z w s F).mp ok).2.1)
    (fun filter hm seq rows => anti_side Z hw pos filter hm seq rows)

end Stem.Limit


end InfinitaryCombinatorics.CountableSupport
