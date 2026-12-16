import InfinitaryCombinatorics.PCF.ReversePass

/-!
# One divergent budget, read on the original outer cut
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
theorem CutLaw.packet_budget (w : CutLaw E i U) (hi : Order.cof (Iio i) = ℵ₀)
    (P₀ : ℕ → Point δ → Prop) (h : ∀ m, U.Eventually (P₀ m)) :
    ∃ g, HeightDiverges U g ∧ U.Eventually fun j => ∀ m < g j, P₀ m j := by
  obtain ⟨e,he,hc⟩ := site_sequence hi
  let Z : Set (Point δ × ℕ) := {x | ¬P₀ (x.2-1) x.1 ∨ x.1 ≤ e (x.2-1)}
  have hz : U.Eventually (floorSites Z 0) := by
    refine U.eventually_mono w.sites ?_
    intro j hj
    obtain ⟨m,hm⟩ := hc j hj.2
    exact ⟨m,Nat.zero_le _,Or.inr hm⟩
  have hw (m : ℕ) (_ : 0 ≤ m) : U.Eventually fun j => (j,m+1) ∉ Z := by
    apply U.eventually_mono (U.eventually_and (h m) (w.finalSeg _ (he m)))
    exact fun _ hj hz => hz.elim (fun hn => hn hj.1) (fun hle => hj.2.not_ge hle)
  obtain ⟨g,hg,hg'⟩ := first_floor_hit hz hw
  exact ⟨g,hg,U.eventually_mono hg' fun _ hj m hm => Classical.byContradiction
    (fun hn => hj.2 m (Nat.zero_le _) hm (Or.inl hn))⟩

theorem CutLaw.base_trace (w : CutLaw E i U) (h : CutRowData k μ G C) :
    ∀ ρ < k i, U.Eventually fun j => ρ < k j := by
  intro ρ hρ
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) w.strict_limit)
  obtain ⟨j,hj,hk⟩ := h.continuous i hi ρ hρ
  exact U.eventually_mono (w.finalSeg _ hj) fun _ hx => hk.trans (h.strict hx)

end InfinitaryCombinatorics.PCF
