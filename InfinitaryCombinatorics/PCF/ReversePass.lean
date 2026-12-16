import InfinitaryCombinatorics.PCF.ReversalAlternatives

/-!
# Exact low tests on any real address map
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
theorem CutRowData.array_small (h : CutRowData k μ G C) (hA : #A ≤ δ)
    (y : Point δ × ℕ) : #A < rowArray k y :=
  hA.trans_lt ((h.large y.1).trans (base_lt_horizontalRow k y.2 y.1))

theorem CutRowData.floor_of_read (h : CutRowData k μ G C) (hA : #A ≤ δ)
    (hp : J'.IsProper) (p : A → Point δ × ℕ)
    (ht : HasTrueCofinality (frame (rowArray k ∘ p) J') (length (finStep (k i) (r₀+1)))) :
    J'.Eventually fun x => FloorPass (k i) G r₀ (p x) := by
  have hw := (h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) (h.array_small hA) hp p).mp ht
  refine J'.eventually_mono (J'.eventually_and hw.1 (eventually_below_finStep
    (χ := k i) (P := fun x ν => p x ∉ G ν) hw.2 r₀)) ?_
  exact fun _ hx => ⟨hx.1,fun n hn => hx.2 n hn (finStep_strictMono _ (Nat.succ_lt_succ hn))⟩

theorem CutRowData.row_floor_matrix (h : CutRowData k μ G C) (hs : (k i).IsSingular) :
    FloorMatrix (k i) (rowArray k) G (fun r => (i,r+1)) :=
  ⟨hs,h.vertical i,rowArray_regular h.aleph,rowArray_progressive h.aleph h.size,h.system,
    fun _ => rfl⟩

end InfinitaryCombinatorics.PCF
