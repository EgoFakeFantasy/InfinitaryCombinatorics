import InfinitaryCombinatorics.PCF.DominantTerminalPanel

/-!
# A finite compact cover by labels on the original cut

Use the filter containing the whole trace on R below i and
every strict tail there. A bound from PCF of an arbitrary older
support would not force a true cofinality on this filter base.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
def TailAddress (k : Point δ → Cardinal.{u}) (R : Set (Point δ))
    (i : Point δ) (n : ℕ) (t : Point δ) : Prop :=
  AtTail (pairedRow k (fun _ => n)) R i (finStep (k t) (n+1))

def RowTest (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (n : ℕ) (t j : Point δ) : Prop :=
  (j,n+1) ∈ B (finStep (k t) (n+1))

theorem tail_address_cover (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (ht : τ < μ) (hi : ∃ j, j < i)
    (hr : ∀ ν < μ, OnSupport (fun j => finStep (k j) (n+1)) R ν →
      ν ∈ range (fun j => finStep (k j) (n+1))) :
    ∃ Y : Set (Point δ), Y.Finite ∧ (∀ s ∈ Y, (s,n+1) ∈ B τ ∧ TailAddress k R i n s) ∧
      ∀ W, CutLaw R i W → (W.Eventually fun t => (t,n+1) ∈ B τ) →
        ∃ s ∈ Y, W.Eventually (RowTest k B n s) := by
  classical
  let X := {j ∈ R ∩ Iio i | (j,n+1) ∈ B τ}
  let J := cutWindow X i hi
  let K := {s : Point δ // (s,n+1) ∈ B τ ∧ TailAddress k R i n s}
  let Q (s : K) := RowTest k B n s.val
  have hex : ∃ A : Finset K, J.Eventually (finitePredicateUnion Q A) := by
    by_contra hn
    have hA (A : Finset K) : (J.extendBy (finitePredicateUnion Q A)).IsProper :=
      by
        rw [Ideal.extendBy_isProper_iff_not_eventually]
        exact fun h => hn ⟨A,h⟩
    obtain ⟨W,hw,hle,hsm⟩ := exists_ultrafilterDual_ideal_extending_family J Q hA
    obtain ⟨hl,hx⟩ := cutWindow.law hw hle (C := R) inter_subset_left
    have he : W.Eventually fun t => (t,n+1) ∈ B τ := W.eventually_mono hx fun _ hy => hy.2
    obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed
      (a := pairedRow k (fun _ => n)) (fun j => rowArray_regular hk (j,n+1)) hw
    have hlt := (pairedRow_le_of_generator hk hp hB hw hν he).trans_lt ht
    have ha : AtTail (pairedRow k (fun _ => n)) R i ν := ⟨W,hl,hν⟩
    obtain ⟨s,hs⟩ := hr ν hlt ha.onSupport
    have hs' : rowArray k (s,n+1) = ν := hs
    have hm : (s,n+1) ∈ B τ := by
      apply ((hB.closed _).subset : pcfClosure (rowArray k) (B τ) ⊆ _)
      change OnSupport (rowArray k) (B τ) (rowArray k (s,n+1))
      rw [hs']
      have hz := hw.pushforward (fun j => (j,n+1))
      exact ⟨_,hz,fun hh => (hz.small_iff_not_eventually _).mp hh he,
        (raw_height_iff hk hp hw (fun _ => n) ν).mpr hν⟩
    change finStep (k s) (n+1) = ν at hs
    have hes : TailAddress k R i n s := by
      unfold TailAddress
      rw [hs]
      exact ha
    apply (hw.small_iff_not_eventually _).mp (hsm ⟨s,hm,hes⟩)
    change W.Eventually (fun t => (t,n+1) ∈ B (finStep (k s) (n+1)))
    rw [hs]
    exact pairedRow_generator hk hp hB hw hν
  obtain ⟨A,t,hti,hcover⟩ := hex
  refine ⟨Subtype.val '' (A : Set K),A.finite_toSet.image _,?_,?_⟩
  · rintro _ ⟨s,_,rfl⟩
    exact s.property
  intro W hW he
  have hcov : W.Eventually (finitePredicateUnion Q A) :=
    W.eventually_mono (W.eventually_and (W.eventually_and hW.sites he) (hW.finalSeg t hti))
      fun _ h => not_not.mp (hcover _ h.1 h.2)
  obtain ⟨s,hs,hs'⟩ := hW.ultra.exists_eventually_of_finset_cover (P := Q) A hcov
  exact ⟨s.val,⟨s,hs,rfl⟩,hs'⟩

end InfinitaryCombinatorics.PCF
