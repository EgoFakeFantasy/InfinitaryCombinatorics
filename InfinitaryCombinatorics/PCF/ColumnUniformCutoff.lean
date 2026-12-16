import InfinitaryCombinatorics.PCF.NestedColumnSeparation

/-!
# One vertical cutoff avoids every opposite generator, even at earlier target indices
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
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}
theorem NestedTrace.uniform_avoid (r : NestedTrace k μ G T b)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (ho : ∀ i ∈ T, (j,0) ∉ G (horizontalRow k 0 i)) :
    ∃ a : ℕ, ∀ n ≥ a, ∀ i ∈ T, (j,n+1) ∉ G (horizontalRow k 0 i) := by
  classical
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  by_contra! hn
  choose m hm t ht hh using hn
  choose s hs using fun n => exists_gt (t n)
  obtain ⟨i,hi,hl⟩ := r.stationary _ (cut_countable_club hd h.uncountable
    (A := fun n => Ici (s n)) fun _ => isClub_Ici _)
  obtain ⟨N,hN⟩ := missing_pure_tail h.aleph h.vertical h.system (ho i hi)
  have hti := (hs N).trans_le (show s N ≤ i from mem_iInter.mp hl N)
  exact hN _ (hm N) (h.system.transitive _ _
    (r.nested i hi (t N) (ht N) hti) (hh N))

def MissesColumn (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (S T : Set (Point δ)) (a : ℕ) : Prop :=
  ∀ i ∈ T, ∀ x ∈ columnMenu S a, x ∉ G (horizontalRow k 0 i)

end InfinitaryCombinatorics.PCF
