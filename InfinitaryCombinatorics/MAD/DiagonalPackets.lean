import InfinitaryCombinatorics.MAD.ChainDetection
import InfinitaryCombinatorics.MAD.CommonSeedThreshold

/-!
# Finite packets along a prescribed decreasing sequence

Each test can use its own packets. Only levels and finite cutoffs will
have to be shared. Every infinite subunion stays positive, even for an
arbitrary AD extension of an admissible Fσ ideal.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set MADTheory

def DiagonalPackets (K : SetIdeal ℕ) (D : ℕ → Set ℕ) : Prop :=
  ∃ P : ℕ → Set ℕ, (∀ n, (P n).Finite ∧ P n ⊆ D n ∩ Ici n) ∧
    ∀ S : Set ℕ, S.Infinite → Positive K (⋃ n ∈ S, P n)

variable {K : SetIdeal ℕ} {D : ℕ → Set ℕ}

theorem DiagonalPackets.positive (packs : DiagonalPackets K D) (dec : Antitone D)
    (n : ℕ) : Positive K (D n) := by
  obtain ⟨P,inside,live⟩ := packs
  intro h
  apply live (Ici n) (infinite_of_forall_exists_gt fun k =>
    ⟨n+k+1,mem_Ici.mpr (by omega),by omega⟩)
  apply K.subset_small h
  intro x hx
  obtain ⟨i,hi,m⟩ := mem_iUnion₂.mp hx
  exact dec hi ((inside i).2 m).1

theorem DiagonalPackets.localize {Y : Set ℕ} (h : DiagonalPackets K (fun n => D n ∩ Y)) :
    DiagonalPackets (K.localize (· ∈ Y)) D := by
  obtain ⟨P,inside,live⟩ := h
  refine ⟨P,fun n => ⟨(inside n).1,fun _ m =>
    ⟨((inside n).2 m).1.1,((inside n).2 m).2⟩⟩,fun S inf sm => live S inf ?_⟩
  change K.Small (fun x => x ∈ (⋃ n ∈ S, P n) ∧ x ∈ Y) at sm
  apply K.subset_small sm
  intro x hx
  obtain ⟨i,_,m⟩ := mem_iUnion₂.mp hx
  exact ⟨hx,((inside i).2 m).1.2⟩

end InfinitaryCombinatorics.SetIdeal

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal
variable {J : SetIdeal ℕ} {A : Set (Set ℕ)} {D : ℕ → Set ℕ}

theorem ADMod.diagonal_packets (ha : ADMod J A) (hj : Admissible J) (fs : FSigma J)
    (dec : Antitone D) (pos : ∀ n, Positive (generatedMod J A) (D n)) :
    DiagonalPackets (generatedMod J A) D := by
  obtain ⟨Z,live,almost⟩ := ha.generatedMod_pPlus hj fs.positivePseudointersections D dec pos
  let avoid (n : ℕ) := (Z \ D n) ∪ Iio n
  obtain ⟨P,spec,large⟩ := ha.positive_packets hj fs live avoid
    (fun n => Set.Finite.union (almost n) (finite_Iio n))
  refine ⟨P,fun n => ⟨(spec n).1,?_⟩,large⟩
  intro x hx
  obtain ⟨m,out⟩ := (spec n).2 hx
  exact ⟨by_contra fun h => out (Or.inl ⟨m,h⟩),mem_Ici.mpr <| le_of_not_gt fun h => out (Or.inr h)⟩

theorem ADMod.diagonal_packets_iff (ha : ADMod J A) (hj : Admissible J) (fs : FSigma J)
    (dec : Antitone D) :
    DiagonalPackets (generatedMod J A) D ↔ ∀ n, Positive (generatedMod J A) (D n) :=
  ⟨fun h => h.positive dec,ha.diagonal_packets hj fs dec⟩

end InfinitaryCombinatorics.MADTheory

namespace InfinitaryCombinatorics.SetIdeal
open Set MADTheory

theorem FSigma.diagonal_packets {J : SetIdeal ℕ} {D : ℕ → Set ℕ} (fs : FSigma J)
    (hj : Admissible J) (dec : Antitone D) (pos : ∀ n, Positive J (D n)) :
    DiagonalPackets J D := by
  have ha : ADMod J ∅ := ⟨fun _ h => h.elim,fun _ h => h.elim⟩
  have eq : generatedMod J ∅ = J := generatedMod_eq_of_smallFamily (fun _ h => h.elim)
  rw [← eq]
  exact ha.diagonal_packets hj fs dec (by rwa [eq])

end InfinitaryCombinatorics.SetIdeal
