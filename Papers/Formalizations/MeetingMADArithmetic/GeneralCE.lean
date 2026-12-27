import Formalizations.MeetingMADArithmetic.Dyadic
import Formalizations.MeetingMADArithmetic.Native

namespace Formalizations.MeetingMADArithmetic

open Set InfinitaryCombinatorics
open InfinitaryCombinatorics.SetIdeal
open Formalizations.MeetingMAD

universe u
variable {X : Type u}

/-- Actual physical cone escape. The states have only countable chain
upper bounds; no global countable directedness or compatibility is assumed.
Type-zero states suffice for the arithmetic obstruction below. -/
def ActualConeEscape (J : SetIdeal X) : Prop :=
  ∀ (P : Type) [Preorder P], ChainUpper P →
    ∀ (Φ : P → Set X), (∀ a b, a ≤ b → (Φ a \ Φ b).Finite) →
    ∀ p : P, (∀ q, p ≤ q → J.Small (· ∈ Φ q)) →
    ∀ R : Set X, ¬J.Small (· ∈ R) →
    ∃ q, p ≤ q ∧ ∃ S ⊆ R, ¬J.Small (· ∈ S) ∧
      ∀ u, q ≤ u → (S ∩ Φ u).Finite

def PositiveDiagonal (J : SetIdeal X) : Prop :=
  ∀ A : ℕ → Set X, (∀ n, ¬J.Small (· ∈ A n)) →
    (∀ i j, i ≤ j → (A j \ A i).Finite) →
    ∃ S ⊆ A 0, ¬J.Small (· ∈ S) ∧ ∀ n, (S \ A n).Finite

theorem square_actualConeEscape : ActualConeEscape squareIdeal := by
  intro P inst hc Φ hm p hs R hR
  exact actual_square_cone_escape R hR hc Φ hm p hs

theorem square_positiveDiagonal : PositiveDiagonal squareIdeal :=
  actual_square_positive_diagonal

theorem separated_finite_tail {D : ℕ → Finset ℤ} (hD : Separated D)
    {F : Set ℤ} (hF : F.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, Disjoint (↑(D n) : Set ℤ) F := by
  classical
  let S : Set ℕ := ⋃ x ∈ F, {n | x ∈ D n}
  have hS : S.Finite := hF.biUnion (fun x hx => by
    apply Set.Subsingleton.finite
    intro i hi j hj
    exact separated_disjoint hD hi hj)
  obtain ⟨M,hM⟩ := hS.bddAbove
  refine ⟨M+1,fun n hn => Set.disjoint_left.mpr ?_⟩
  intro x hx hxf
  have hh : n ∈ S := Set.mem_iUnion₂.mpr ⟨x,hxf,hx⟩
  have hle : n ≤ M := hM hh
  omega

/-- A criterion beyond the specific square: CE plus positive
pseudointersections excludes a reduction from bounded-cube sets. -/
theorem no_cube_map_of_CE {J : SetIdeal X} (hJ : J.IsProper)
    (hCE : ActualConeEscape J) (hP : PositiveDiagonal J) (f : X → ℕ) :
    ¬(∀ A : Set ℤ, CubeSmall A → J.Small (fun x => (f x : ℤ) ∈ A)) := by
  classical
  intro hf
  let R (e : ℕ) : Set X := {x : X | ∃ n, (f x : ℤ) ∈ dyadic e n}
  have hfinite (n : ℕ) : J.Small (fun x => f x ≤ n) := by
    have h := hf (Set.Icc 0 (n : ℤ)) (cubeSmall_of_finite (Set.finite_Icc _ _))
    apply J.subset_small h
    intro x hx
    exact ⟨Int.natCast_nonneg _,by exact_mod_cast hx⟩
  have hparity : ∃ e : ℕ, ¬J.Small (· ∈ R e) := by
    by_contra! hh
    have h0 := hfinite 0
    have h1 := J.union_small (hh 0) (hh 1)
    apply hJ
    apply J.subset_small (J.union_small h0 h1)
    intro x hx
    by_cases hz : f x = 0
    · exact Or.inl (by omega)
    · have hp : 0 < f x := by omega
      obtain ⟨e,he,n,hn⟩ := dyadic_cover hp
      have he' : e = 0 ∨ e = 1 := by omega
      rcases he' with rfl | rfl
      · exact Or.inr (Or.inl ⟨n,hn⟩)
      · exact Or.inr (Or.inr ⟨n,hn⟩)
  obtain ⟨e,he⟩ := hparity
  let D := dyadic e
  have hsep : Separated D := dyadic_separated e
  let L (n : ℕ) := R e ∩ {x : X | n < f x}
  have hL (n : ℕ) : ¬J.Small (· ∈ L n) := by
    intro hh
    apply he
    apply J.subset_small (J.union_small (hfinite n) hh)
    intro x hx
    rcases le_or_gt (f x) n with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
  have hLmono (i j : ℕ) (hij : i ≤ j) : (L j \ L i).Finite := by
    apply Set.Finite.subset (Set.finite_empty : (∅ : Set X).Finite)
    intro x hx
    exact (hx.2 ⟨hx.1.1,lt_of_le_of_lt hij hx.1.2⟩).elim
  obtain ⟨Q,hQL,hQ,hQfin⟩ := hP L hL hLmono
  have hQR : Q ⊆ R e := fun x hx => (hQL hx).1
  have hQcut (n : ℕ) : (Q ∩ {x : X | f x ≤ n}).Finite :=
    (hQfin n).subset (fun x hx => ⟨hx.1,fun hh => by
      have hle : f x ≤ n := hx.2
      have hlt : n < f x := hh.2
      omega⟩)
  let Φ : State D → Set X := fun A => {x ∈ Q | (f x : ℤ) ∈ global A.val}
  have hsmall (A : State D) : J.Small (· ∈ Φ A) :=
    J.subset_small (hf _ (A.global_small hsep)) (fun _ hx => hx.2)
  have hmono (A B : State D) (hab : A ≤ B) : (Φ A \ Φ B).Finite := by
    obtain ⟨N,hN⟩ := hab
    let F : Set ℤ := ⋃ i ∈ (↑(Finset.range N) : Set ℕ), (↑(D i) : Set ℤ)
    have hF : F.Finite := (Finset.range N).finite_toSet.biUnion (fun i _ => (D i).finite_toSet)
    obtain ⟨M,hM⟩ := hF.bddAbove
    apply (hQcut M.toNat).subset
    rintro x ⟨hx,hx'⟩
    obtain ⟨i,hi⟩ := hx.2
    have hiN : i < N := by
      by_contra! hh
      exact hx' ⟨hx.1,i,hN i hh hi⟩
    have hpoint : (f x : ℤ) ∈ F := Set.mem_iUnion₂.mpr
      ⟨i,Finset.mem_range.mpr hiN,A.property.1 i hi⟩
    have hle : (f x : ℤ) ≤ M := hM hpoint
    have hMnonneg : 0 ≤ M := (Int.natCast_nonneg _).trans hle
    have hcast : (M.toNat : ℤ) = M := Int.toNat_of_nonneg hMnonneg
    have hnat : f x ≤ M.toNat := by omega
    exact ⟨hx.1,hnat⟩
  obtain ⟨q,hq,S,hSQ,hS,hclear⟩ := hCE (State D) (state_chainUpper D)
    Φ hmono (State.empty D) (fun q _ => hsmall q) Q hQ
  let T (n : ℕ) : Finset ℤ := (D n).filter (fun z => ∃ x ∈ S, (f x : ℤ) = z)
  have hT (n : ℕ) : T n ⊆ D n := Finset.filter_subset _ _
  have hglob : global T = (fun x : X => (f x : ℤ)) '' S := by
    ext z
    constructor
    · rintro ⟨n,hn⟩
      exact (Finset.mem_filter.mp hn).2
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨n,hn⟩ := hQR (hSQ hx)
      exact ⟨n,Finset.mem_filter.mpr ⟨hn,x,hx,rfl⟩⟩
  have hpos : Positive (fun n => cubeRank (D n)) (fun n => (↑(T n) : Set ℤ)) := by
    apply (positive_iff_not_small _ _).2
    intro h
    apply hS
    apply J.subset_small (hf _ (global_cubeSmall_of_small hsep hT h))
    intro x hx
    rw [hglob]
    exact ⟨x,hx,rfl⟩
  obtain ⟨B,hqB,hhit⟩ := state_denseHit D q (fun n => (↑(T n) : Set ℤ))
    (fun n x hx => hT n hx) hpos
  have hfin := (hclear B hqB).image (fun x : X => (f x : ℤ))
  obtain ⟨N,hN⟩ := separated_finite_tail hsep hfin
  apply hhit
  refine ⟨N,fun n hn => Set.disjoint_left.mpr ?_⟩
  intro z hz hzB
  obtain ⟨x,hx,heq⟩ := (Finset.mem_filter.mp hz).2
  have hz' : z ∈ B.val n := hzB
  have hxΦ : x ∈ Φ B := ⟨hSQ hx,n,by simpa only [heq] using hz'⟩
  exact Set.disjoint_left.mp (hN n hn) (hT n hz) ⟨x,⟨hx,hxΦ⟩,heq⟩

theorem no_nat_cube_map_of_CE {J : SetIdeal X} (hJ : J.IsProper)
    (hCE : ActualConeEscape J) (hP : PositiveDiagonal J) (f : X → ℕ) :
    ¬(∀ A : Set ℕ, natCubeSmall A → J.Small (fun x => f x ∈ A)) := by
  intro h
  apply no_cube_map_of_CE hJ hCE hP f
  intro S hS
  apply h {n | (n : ℤ) ∈ S}
  apply cubeSmall_mono _ hS
  rintro _ ⟨n,hn,rfl⟩
  exact hn

theorem no_katetov_of_CE_cube {Y : Type} {J : SetIdeal Y} (hJ : J.IsProper)
    (hCE : ActualConeEscape J) (hP : PositiveDiagonal J) (K : SetIdeal ℕ)
    (hK : ∀ A : Set ℕ, natCubeSmall A → K.Small (· ∈ A)) :
    ¬Katetov K J := by
  rintro ⟨f,hf⟩
  exact no_nat_cube_map_of_CE hJ hCE hP f (fun A hA => hf A (hK A hA))

theorem no_katetov_of_CE_AP {Y : Type} {J : SetIdeal Y} (hJ : J.IsProper)
    (hCE : ActualConeEscape J) (hP : PositiveDiagonal J) (K : SetIdeal ℕ)
    (hK : ∀ A : Set ℕ, natAPSmall A → K.Small (· ∈ A)) :
    ¬Katetov K J :=
  no_katetov_of_CE_cube hJ hCE hP K (fun A hA => hK A (cubeSmall_apSmall hA))

theorem no_katetov_of_CE_Folkman {Y : Type} {J : SetIdeal Y} (hJ : J.IsProper)
    (hCE : ActualConeEscape J) (hP : PositiveDiagonal J) (K : SetIdeal ℕ)
    (hK : ∀ A : Set ℕ, natFolkmanSmall A → K.Small (· ∈ A)) :
    ¬Katetov K J :=
  no_katetov_of_CE_cube hJ hCE hP K (fun A hA => hK A (cubeSmall_folkmanSmall hA))

end Formalizations.MeetingMADArithmetic

