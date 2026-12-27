import Formalizations.MeetingMAD.UniformReceiver
import Formalizations.MeetingMAD.GrammarReceiver
import Formalizations.MeetingMAD.SquareBorel

namespace Formalizations.MeetingMAD

open Set
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal

/-- The original deterministic grammar pays the entire actual meeting
interface, via its genuine hereditary reduction and source P+. -/
theorem grammar_square_uniform_source (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (hfin : ∀ n, (D n).Finite) (res : GrammarReserve g) :
    SquareUniformSource (grammarIdeal g height D res) where
  diagonal := grammarIdeal_positive_diagonal g height D hfin res
  hereditaryMap := by
    intro Q hQ
    obtain ⟨f,hf,_,hsmall⟩ := grammar_restriction_square_map g height D hfin res Q hQ
    exact ⟨f,hf,hsmall⟩

theorem squareIdeal_Kuniform (Q : Set SquarePoint) (hQ : squareIdeal.Positive Q) :
    ∃ h : SquarePoint → SquarePoint, (∀ p, h p ∈ Q) ∧
      (∀ U : Set SquarePoint, U.Finite → (h ⁻¹' U).Finite) ∧
      ∀ U : Set SquarePoint, squareIdeal.Small (· ∈ U) → squareIdeal.Small (· ∈ h ⁻¹' U) := by
  have eq := squareGrammar_ideal_eq
  have hQ' : (grammarIdeal squareGrammar id SquareDomain squareGrammar_reserve).Positive Q := by rwa [eq]
  obtain ⟨h,hh,hfinite,hsmall⟩ := grammarIdeal_Kuniform squareGrammar id SquareDomain squareDomain_finite squareGrammar_reserve Q hQ'
  rw [eq] at hsmall
  exact ⟨h,hh,hfinite,hsmall⟩

/-- A concrete same-domain hull of an ideal below the square. We retain
an actual positive source restriction with finite target fibers. -/
def squareHull (R : Set SquarePoint) (f : SquarePoint → ℕ) : SetIdeal ℕ where
  Small U := squareIdeal.Small (fun p => p ∈ R ∧ U (f p))
  empty_small := squareIdeal.subset_small squareIdeal.empty_small (fun _ h => h.2)
  subset_small h hsub := squareIdeal.subset_small h (fun p h => ⟨h.1,hsub _ h.2⟩)
  union_small h h' := squareIdeal.subset_small (squareIdeal.union_small h h') (fun p hp => by
    rcases hp.2 with e | e
    · exact Or.inl ⟨hp.1,e⟩
    · exact Or.inr ⟨hp.1,e⟩)

theorem squareHull_proper {R : Set SquarePoint} {f : SquarePoint → ℕ} (hR : squareIdeal.Positive R) :
    (squareHull R f).IsProper := by
  intro bad
  exact hR (squareIdeal.subset_small bad (fun _ h => ⟨h,trivial⟩))

theorem squareHull_uniformSource (R : Set SquarePoint) (f : SquarePoint → ℕ)
    (hf : ∀ U : Set ℕ, U.Finite → (R ∩ f ⁻¹' U).Finite) : SquareUniformSource (squareHull R f) where
  diagonal := by
    intro A hp hsub
    let Q : ℕ → Set SquarePoint := fun n => squarePull R f (A n)
    have hQ n : squareIdeal.Positive (Q n) := hp n
    have hsubQ (i j : ℕ) (hij : i ≤ j) : (Q j \ Q i).Finite :=
      (hf _ (hsub i j hij)).subset (fun p hp => ⟨hp.1.1,hp.1.2,fun h => hp.2 ⟨hp.1.1,h⟩⟩)
    obtain ⟨T,hT,hpT,ht⟩ := actual_square_positive_diagonal Q hQ hsubQ
    refine ⟨f '' T,?_,?_,fun n => ?_⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact (hT hp).2
    · intro hbad
      exact hpT (squareIdeal.subset_small hbad (fun p hp => ⟨(hT hp).1,p,hp,rfl⟩))
    · apply ((ht n).image f).subset
      rintro _ ⟨⟨p,hp,rfl⟩,hn⟩
      exact ⟨p,⟨hp,fun h => hn h.2⟩,rfl⟩
  hereditaryMap := by
    intro X hX
    let Q := squarePull R f X
    obtain ⟨h,hh,_,hsmall⟩ := squareIdeal_Kuniform Q hX
    let h' := f ∘ h
    refine ⟨h',fun p => (hh p).2,fun U hU => ?_⟩
    exact squareIdeal.subset_small (hsmall (squarePull R f U) hU) (fun p hp => ⟨(hh p).1,hp⟩)

noncomputable def squareHullCode (R : Set SquarePoint) (f : SquarePoint → ℕ) (χ : ℕ → Bool) : SquareCode := by
  classical
  exact fun p => if p ∈ R then χ (f p) else false

theorem squareHullCode_continuous (R : Set SquarePoint) (f : SquarePoint → ℕ) :
    Continuous (squareHullCode R f) := by
  classical
  apply continuous_pi
  intro p
  by_cases hp : p ∈ R
  · simpa [squareHullCode,hp] using (continuous_apply (f p) : Continuous fun χ : ℕ → Bool => χ (f p))
  · simpa [squareHullCode,hp] using (continuous_const : Continuous fun _ : ℕ → Bool => false)

theorem squareHullCode_small_iff (R : Set SquarePoint) (f : SquarePoint → ℕ) (χ : ℕ → Bool) :
    (squareHull R f).Small (fun n => χ n = true) ↔
      squareIdeal.Small (fun p => squareHullCode R f χ p = true) := by
  classical
  have he (p : SquarePoint) : (p ∈ R ∧ χ (f p) = true) ↔ squareHullCode R f χ p = true := by
    by_cases hp : p ∈ R <;> simp [squareHullCode,hp]
  constructor
  · intro h
    exact squareIdeal.subset_small h (fun p hp => (he p).2 hp)
  · intro h
    exact squareIdeal.subset_small h (fun p hp => (he p).1 hp)

/-- The hull really is F_sigma on the original domain, via a continuous
pullback of the closed finite-rank cap exhaustion. -/
theorem squareHull_Fsigma (R : Set SquarePoint) (f : SquarePoint → ℕ) :
    ∃ C : ℕ → Set (ℕ → Bool), (∀ n, IsClosed (C n)) ∧
      {χ : ℕ → Bool | (squareHull R f).Small (fun x => χ x = true)} = ⋃ n, C n := by
  let C : ℕ → Set (ℕ → Bool) := fun n => (squareHullCode R f) ⁻¹' squareCapCode n
  refine ⟨C,fun n => (squareCapCode_isClosed n).preimage (squareHullCode_continuous R f),?_⟩
  ext χ
  change (squareHull R f).Small (fun x => χ x = true) ↔ χ ∈ ⋃ n, C n
  rw [squareHullCode_small_iff]
  change squareHullCode R f χ ∈ {ψ : SquareCode | squareIdeal.Small (fun p => ψ p = true)} ↔ _
  rw [squareIdeal_closed_exhaustion]
  simp [C]

/-- Exact same-domain hull characterization for the square down-cone.
The hull pays the full structural receiver, is proper F_sigma, and
contains the given source ideal. Its construction uses actual positive
finite-fiber pruning, not an arbitrary encompassing submeasure. -/
structure SquareHullWitness (I H : SetIdeal ℕ) : Prop where
  proper : H.IsProper
  finite : ∀ U : Set ℕ, U.Finite → H.Small (· ∈ U)
  extendsIdeal : ∀ U : Set ℕ, I.Small (· ∈ U) → H.Small (· ∈ U)
  fsigma : ∃ C : ℕ → Set (ℕ → Bool), (∀ n, IsClosed (C n)) ∧
    {χ : ℕ → Bool | H.Small (fun x => χ x = true)} = ⋃ n, C n
  receiver : SquareUniformSource H

theorem katetov_square_iff_actual_hull (I : SetIdeal ℕ)
    (fin : ∀ U : Set ℕ, U.Finite → I.Small (· ∈ U)) :
    Katetov I squareIdeal ↔ ∃ H : SetIdeal ℕ, SquareHullWitness I H := by
  constructor
  · rintro ⟨f,hf⟩
    have hfib (x : ℕ) : squareIdeal.Small (fun p => f p ∈ ({x} : Set ℕ)) := hf _ (fin _ (finite_singleton _))
    obtain ⟨R,_,hR,hfinite⟩ := square_map_finite_fibers f univ squareIdeal_proper hfib
    refine ⟨squareHull R f,⟨squareHull_proper hR,?_,?_,squareHull_Fsigma R f,squareHull_uniformSource R f hfinite⟩⟩
    · intro U hU
      exact square_finite_small _ (hfinite U hU)
    · intro U hU
      exact squareIdeal.subset_small (hf U hU) (fun p hp => hp.2)
  · rintro ⟨H,hH⟩
    obtain ⟨f,_,hf⟩ := hH.receiver.hereditaryMap univ hH.proper
    exact ⟨f,fun U hU => hf U (hH.extendsIdeal U hU)⟩

end Formalizations.MeetingMAD