import Formalizations.UniversalNull.FiniteMassBound
import Formalizations.UniversalNull.CantorWindows

/-! Internal subsets of the numeral n are in bijection with all
binary words of length n. The internal words of a clopen at a deciding
length are precisely the words observed in that clopen. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

variable (U : StandardWorld.{u})

theorem StandardWorld.prefix_inj {n : ℕ} {x y}
    (hx : U.model.MemberSubset x (U.nat n)) (hy : U.model.MemberSubset y (U.nat n))
    (e : restrictBits n (U.read x) = restrictBits n (U.read y)) : x = y := by
  have h := (U.agree_iff _ _ _).mpr e
  exact U.extensional.eq_of_same_members x y fun i =>
    ⟨fun a => (h i (hx _ a)).mp a,fun a => (h i (hy _ a)).mpr a⟩

theorem StandardWorld.finite_prefix (n : ℕ) (x : Bits) :
    ∃ y, U.model.MemberSubset y (U.nat n) ∧ restrictBits n (U.read y) = restrictBits n x := by
  obtain ⟨y,e⟩ := U.finite_bits x n
  refine ⟨y,?_,funext fun i => ?_⟩
  · intro t ht
    obtain ⟨j,h,_,rfl⟩ := (e t).mp ht
    exact U.lt_check h
  change U.read y i.val = x i.val
  rw [Bool.eq_iff_iff,U.digit,e]
  exact ⟨fun ⟨j,_,b,p⟩ => (U.check_injective p).symm ▸ b,
    fun b => ⟨i.val,i.isLt,b,rfl⟩⟩

theorem StandardWorld.cube_size {n : ℕ} {B}
    (p : U.model.IsPowerSetOf B (U.nat n)) :
    Finite (U.elements B) ∧ Nat.card (U.elements B) = 2 ^ n := by
  let f (i : U.elements B) := restrictBits n (U.read i.val)
  have b : Function.Bijective f := by
    constructor
    · intro i j h
      exact Subtype.ext (U.prefix_inj ((p _).mp i.property) ((p _).mp j.property) h)
    intro a
    let x : Bits := fun j => if g : j < n then a ⟨j,g⟩ else false
    obtain ⟨y,s,e⟩ := U.finite_prefix n x
    refine ⟨⟨y,(p _).mpr s⟩,e.trans ?_⟩
    funext j
    exact dif_pos j.isLt
  refine ⟨Finite.of_injective f b.1,?_⟩
  rw [Nat.card_congr (Equiv.ofBijective f b),Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

def WordSet (W : Window) (n : ℕ) := restrictBits n '' (W : Set Bits)

def ReadsAt (W : Window) (n : ℕ) :=
  ∀ x y : Bits, restrictBits n x = restrictBits n y → (x ∈ W ↔ y ∈ W)

theorem StandardWorld.word_size {n : ℕ} {W : Window} {A}
    (d : ReadsAt W n) (p : CantorMass.Words_d U.model (U.nat n) (U.win W) A) :
    Finite (U.elements A) ∧ Nat.card (U.elements A) = Nat.card (WordSet W n) := by
  let f (i : U.elements A) : WordSet W n :=
    ⟨_,mem_image_of_mem _ ((U.win_spec _ _).mp ((p _).mp i.property).1).2⟩
  have b : Function.Bijective f := by
    constructor
    · intro i j h
      exact Subtype.ext (U.prefix_inj ((p _).mp i.property).2 ((p _).mp j.property).2
        (congrArg Subtype.val h))
    intro a
    obtain ⟨x,hx,t⟩ := a.property
    obtain ⟨y,s,e⟩ := U.finite_prefix n x
    have l := (U.windows.1.isOrdinal U.kp).transitive.memberSubset (U.check_mem n)
    have m := (U.windows.2.1 y).mpr (fun i z => l _ (s i z))
    have q := (U.win_trace m W).mp ((d _ _ e).mpr hx)
    exact ⟨⟨y,(p y).mpr ⟨q,s⟩⟩,Subtype.ext (e.trans t)⟩
  exact ⟨Finite.of_injective f b.1,Nat.card_congr (Equiv.ofBijective f b)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
