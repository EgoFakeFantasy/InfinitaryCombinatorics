import InfinitaryCombinatorics.PCF.ReverseReadout

/-!
# Moving heights preserve both flanks exactly, and force a strict gap
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
  {A : Type u} {J' : Ideal A} {p : A → Point δ × ℕ}
  {r m g : ℕ → ℕ} {z : Point δ → Point δ} {B : Point δ → ℕ}
  {τ₀ : Cardinal.{u}} {r₀ : ℕ}
  {f : ℕ → Cardinal.{u}} {o : A → Point δ} {y : A → ℕ}
theorem ReversalPacket.escape (v : ReversalPacket k G E T W s i U m r f B z)
    (h : CutRowData k μ G C) (hA : #A ≤ δ) (hp : J'.IsProper)
    (hs : U.Le (J'.pushforward o)) (hb : J'.Eventually fun x => y x < B (o x))
    (hy : HeightDiverges J' y) :
    HeightDiverges J' (m ∘ y) ∧
    HasTrueCofinality (frame (movingRow k (z ∘ o) (m ∘ y)) J') (length (horizontalRow k 0 i)) ∧
    HasTrueCofinality (frame (movingRow k (fun x => s (m (y x)) (o x)) (m ∘ y)) J')
      (length (horizontalRow k 0 i)) ∧
    ∀ τ, HasTrueCofinality (frame (movingRow k o (m ∘ y)) J') (length τ) →
      omegaStep (omegaStep (k i)) < τ := by
  have hm : HeightDiverges J' (m ∘ y) := fun n => J'.eventually_mono (hy n)
    fun _ hx => hx.trans (v.increasing _)
  have hr : HeightDiverges J' (r ∘ y) := fun n => J'.eventually_mono (hm n)
    fun x hx => hx.trans_le (v.fixed (y x)).level
  have hw := v.mixed h hA hp hs hb
  exact ⟨hm,(hw.left _).mpr (Or.inr ⟨hr,rfl⟩),(hw.right _).mpr (Or.inr ⟨hr,rfl⟩),
    hw.middle hm⟩

end InfinitaryCombinatorics.PCF
