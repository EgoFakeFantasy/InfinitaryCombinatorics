import InfinitaryCombinatorics.PCF.ReflectedBlockIndex

/-!
# A genuine terminal value and an eventual disjunction for the same law

For every fixed block index m, almost all outer anchors have a
witness. Its terminal value can exceed the original defect.
When it does not, every sufficiently high input row has its
actual address at or beyond the m-th block.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Ideal (Point δ)} {σ : Cardinal.{u}}

/-- All row heights are read on V, as is the terminal value σ. -/
def ScreenedRows (k : Point δ → Cardinal.{u}) (i : Point δ)
    (τ σ : Cardinal.{u}) (m : ℕ) (V : Ideal (Point δ)) : Prop :=
  HasTrueCofinality (frame (horizontalRow k 0) V) (length σ) ∧
    ∃ a : ℕ, ∀ n ≥ a, ∃ ν ≤ σ,
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) V) (length ν) ∧
      (τ < ν ∨ (ν < τ ∧ ∃ t, omegaStep^[m] (k i) ≤ k t ∧ finStep (k t) (n+1) = ν))

theorem RowAnchor.screened_rows (h : RowAnchor μ B j V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (hs : (k i).IsSingular)
    (hB : JechSystem (rowArray k) B) (hT : TracePlateau k μ B T d)
    (hV : CutLaw T i V) (hτ : τ < μ)
    (hex : ∃ a : ℕ, ∀ n ≥ a, ∀ t, k i ≤ k t → finStep (k t) (n+1) ≤ τ →
      (j,n+1) ∈ B (finStep (k t) (n+1)) → omegaStep^[m] (k i) ≤ k t) :
    ∃ σ, ScreenedRows k i τ σ m V := by
  obtain ⟨σ,_,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular hk (t,0)) hV.ultra
  obtain ⟨l,hl⟩ := bounded_finStep_height τ
  obtain ⟨a,ha⟩ := hex
  refine ⟨σ,ht,max d (max l a),fun n hn => ?_⟩
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun t => finStep_regular (hk t) n) hV.ultra
  refine ⟨ν,hT.pure_le_terminal hk hp hB hV ht ((le_max_left _ _).trans hn) hv,hv,?_⟩
  rcases lt_or_ge τ ν with hgt|hle
  · exact Or.inl hgt
  have hla := (le_max_right d (max l a)).trans hn
  obtain ⟨t,hlo,heq⟩ := h.screen_index hk hp hc hg hs hB hT hV hτ
    (ha n ((le_max_right _ _).trans hla)) hv hle
  exact Or.inr ⟨lt_of_le_of_ne hle (fun e =>
    hl n ((le_max_left _ _).trans hla) _ (heq.trans e)),t,hlo,heq⟩

end InfinitaryCombinatorics.PCF
