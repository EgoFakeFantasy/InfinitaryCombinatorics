import InfinitaryCombinatorics.PCF.GapMeshTransfer
import InfinitaryCombinatorics.PCF.LadderProjection
import InfinitaryCombinatorics.PCF.LocalExact

/-!
# A no-holes prefix count forces an eventual fixed translation
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

/-- The comparison is with the *entire prefix*, not with an adjacent
pair. Repetitions and arbitrary initial values are allowed. -/
theorem prefix_translation {L : Type*} [LinearOrder L] {f g : ℕ → L}
    {a R : ℕ} (hf : StrictMono f) (hl : ∀ n ≥ a, f n ≤ g n)
    (hp : ∀ n ≥ a, ∀ r ≥ R, f r ≤ g n → ∃ m ≤ n, g m = f r) :
    ∃ d ≤ R, ∃ b, ∀ n ≥ b, g n = f (n+d) := by
  classical
  have he (m) : ∃ b, ∀ r ≥ b, g m ≠ f r := by
    by_cases hx : ∃ j, g m = f j
    · obtain ⟨j,hj⟩ := hx
      exact ⟨j+1,fun r hr => fun h => (hf (show j < r from hr)).ne (hj.symm.trans h)⟩
    exact ⟨0,fun r _ heq => hx ⟨r,heq⟩⟩
  choose cut hc using he
  let b := max (max R a) ((Finset.range (a+1)).sup cut)
  have ha : a ≤ b := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR : R ≤ b := le_trans (le_max_left _ _) (le_max_left _ _)
  have halt (m r) (hm : m ≤ a) (hr : b ≤ r) : g m ≠ f r :=
    hc m r (le_trans (Finset.le_sup (f := cut) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le hm))) ((le_max_right _ _).trans hr))
  let Cap (n d : ℕ) := ∀ m, a ≤ m → m ≤ n → g m < f (n+d+1)
  have init (n) (hn : a ≤ n) : g n < f (n+R+1) := by
    by_contra! hh
    have hmem (j : Fin (n+2)) : ∃ m : Fin (n+1), g m.val = f (R+j.val) := by
      obtain ⟨m,hm,hm'⟩ := hp n hn (R+j.val) (by omega)
        ((hf.monotone (show R+j.val ≤ n+R+1 by omega)).trans hh)
      exact ⟨⟨m,by omega⟩,hm'⟩
    choose w hw using hmem
    have hw' : Function.Injective w := by
      intro x y hxy
      exact Fin.ext (Nat.add_left_cancel (hf.injective
        ((hw x).symm.trans ((congrArg (fun z : Fin (n+1) => g z.val) hxy).trans (hw y)))))
    have hcard := Fintype.card_le_of_injective w hw'
    simp only [Fintype.card_fin] at hcard
    omega
  let D := {d | ∃ n ≥ b, Cap n d}
  have hR' : R ∈ D :=
    ⟨b,le_rfl,fun m hm hmb => (init _ hm).trans_le (hf.monotone (by omega))⟩
  obtain ⟨d,hd,hmin⟩ := wellFounded_lt.has_min D ⟨R,hR'⟩
  have hle : d ≤ R := le_of_not_gt (hmin _ hR')
  obtain ⟨k,hk,hd⟩ := hd
  have extend (n) (hn : k ≤ n) (hc' : Cap n d) : g (n+1) = f (n+1+d) := by
    have key (r) (hr : n+1+d ≤ r) (h : f r ≤ g (n+1)) : g (n+1) = f r := by
      obtain ⟨m,hm,he⟩ := hp _ (show a ≤ n+1 by omega) r (by omega) h
      have hma : a < m := lt_of_not_ge fun hma => halt m r hma (by omega) he
      have hmn : ¬ m ≤ n := fun hmn =>
        ((hc' m hma.le hmn).trans_le (hf.monotone (show n+d+1 ≤ r by omega))).ne he
      rwa [show m = n+1 by omega] at he
    apply key _ le_rfl
    by_contra! ht
    have hd' : 0 < d := by
      by_contra! he
      exact ht.not_ge (by simpa [show d = 0 by omega] using hl (n+1) (by omega))
    refine hmin (d-1) ?_ (by omega)
    refine ⟨n+1,by omega,fun m hma hm => ?_⟩
    rw [show n+1+(d-1)+1 = n+1+d by omega]
    rcases hm.eq_or_lt with he|hlt
    · exact he ▸ ht
    exact (hc' _ hma (by omega)).trans_le (hf.monotone (by omega))
  have all (n) (hn : k ≤ n) : Cap n d := by
    induction n,hn using Nat.le_induction with
    | base => exact hd
    | succ n hn ih =>
      intro m hma hm
      rcases hm.eq_or_lt with he|hlt
      · rw [he,extend n hn ih]
        exact hf (Nat.lt_succ_self _)
      exact (ih m hma (by omega)).trans_le (hf.monotone (by omega))
  refine ⟨d,hle,k+1,fun n hn => ?_⟩
  obtain _|n := n
  · omega
  exact extend n (by omega) (all _ (by omega))

end InfinitaryCombinatorics.PCF
