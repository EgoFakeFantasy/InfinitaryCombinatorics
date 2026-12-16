import InfinitaryCombinatorics.PCF.LowCutCeiling

/-!
# The terminal screen at a countable source
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {A : Point δ × ℕ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {H g : Point δ → ℕ}

theorem LowCutAtlas.accept (y : LowCutAtlas k i R e v A)
    (hB : JechSystem A B) (hk : ℵ₀ ≤ k i)
    (hp : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i))) :
    ∃ r, ∀ n ≥ r, (i,n) ∈ B (horizontalRow k 0 i) := by
  obtain ⟨ξ,hξ,h⟩ := (hB.generates _).tail_of_minimal_pp
    (omegaStep_singular hk) y.regular y.prog hp
  obtain ⟨r,hr⟩ := below_omegaStep hξ
  refine ⟨r,fun n hn => h (i,n) ?_ ?_⟩
  · rw [y.anchor]
    exact hr.trans_le ((finStep_strictMono _).monotone (by omega))
  rw [y.anchor]
  exact finStep_lt_omegaStep _ _

theorem LowCutAtlas.reject (y : LowCutAtlas k i R e v A)
    (hB : JechSystem A B) (hk : ℵ₀ ≤ k i) (hi : (k i).IsSingular)
    (hc : ∀ ρ < k i, ∃ m, ∀ n ≥ m, ρ < k (e n))
    (hg : HeightDiverges K g) (ht : K.Eventually fun j => LowCutPass k i e v A B (g j) j)
    (hν : ν < horizontalRow k 0 i) :
    K.Eventually fun j => (j,g j) ∉ B ν := by
  by_cases hx : Possible A ν
  · have hr := hx.1
    have hl := (Order.lt_succ_iff.mp
      (show ν < Order.succ (omegaStep (k i)) from hν)).lt_of_ne
      (fun h => (omegaStep_singular hk).not_isRegular (h ▸ hr))
    rcases lt_trichotomy ν (k i) with hv|hv|hv
    · obtain ⟨m,hm⟩ := hc _ hv
      apply K.eventually_mono (K.eventually_and (hg m) ht)
      intro j h hh
      have h' := (hm _ h.1.le).trans h.2.2.1
      exact h'.not_ge (h.2.1.trans_le ((hB.generates ν).le y.regular hh))
    · exact (hi.not_isRegular (hv ▸ hr)).elim
    obtain ⟨l,hl⟩ := below_omegaStep hl
    obtain ⟨q,hq⟩ := mem_finStep_interval hv hl.le
    rw [hq]
    exact K.eventually_mono (K.eventually_and ht (hg q.val)) fun _ h => h.1.2.2.2 _ h.2
  rw [hB.empty _ hx]
  exact K.eventually_of_forall fun _ h => h

end InfinitaryCombinatorics.PCF
