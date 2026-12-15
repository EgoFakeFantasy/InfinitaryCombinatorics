import InfinitaryCombinatorics.PCF.ReflectingSiteLaw

/-!
# Choose one reflecting site law at every admissible depth
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
/-- A site supporting arbitrarily deep laws already supports a single law
valid at each depth. A site with no such support uses a total fallback. -/
theorem choose_reflecting_site (hy : Antitone Y₀) (hU : CutLaw (Y₀ 0) i U)
    (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ)) (j : Point δ) :
    ∃ W, CutLaw (Y₀ 0) i W ∧ ∀ l, (∃ Z, ReflectingSiteLaw μ B (Y₀ l) i j Z) →
      ReflectingSiteLaw μ B (Y₀ l) i j W := by
  let J := {l : ℕ // ∃ Z, ReflectingSiteLaw μ B (Y₀ l) i j Z}
  by_cases he : Nonempty J
  · let G (l : J) := {W | ReflectingSiteLaw μ B (Y₀ l.val) i j W}
    have hg (l : J) : ∃ W ∈ G l, W.IsUltrafilterDual := by
      obtain ⟨W,hw⟩ := l.property
      exact ⟨W,hw,hw.cut.ultra⟩
    have hd (l r : J) : ∃ t : J, G t ⊆ G l ∧ G t ⊆ G r := by
      rcases le_total l.val r.val with h|h
      · exact ⟨r,fun _ hw => ReflectingSiteLaw.enlarge hw (hy h),Subset.rfl⟩
      · exact ⟨l,Subset.rfl,fun _ hw => ReflectingSiteLaw.enlarge hw (hy h)⟩
    obtain ⟨W,hW⟩ := law_cluster_of_directed (G := G) he hg hd
    have hw (l : J) : ReflectingSiteLaw μ B (Y₀ l.val) i j W :=
      ReflectingSiteLaw.cluster (hW l) fun _ h => h
    exact ⟨W,(hw he.some).cut.enlarge (hy (Nat.zero_le _)),fun l hl => hw ⟨l,hl⟩⟩
  exact ⟨U,hU,fun l hl => (he ⟨⟨l,hl⟩⟩).elim⟩

end InfinitaryCombinatorics.PCF
