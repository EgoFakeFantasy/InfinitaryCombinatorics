import InfinitaryCombinatorics.PCF.UniformPeakSeparation

/-!
# Capture every low spectral label of a pure peak inside one cap
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
/-- A bounded spectral value of an original peak row is not merely
numerically below some later cap. Its entire generator is contained
in that cap, using the original range hypothesis and closure. -/
theorem PeakGeneratorGrid.low_contained (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hv : ν < μ)
    (ho : OnSupport (pairedRow k (fun _ => p n)) H ν) :
    ∃ l ∈ H, G ν ⊆ G (finStep (k l) (p n+1)) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨s,heq⟩ := h.rows _ _ hv ho
  subst ν
  obtain ⟨t,hst⟩ := exists_gt s
  obtain ⟨l,hl,htl⟩ := stationary_isCofinal h.stationary t
  obtain ⟨U,hu,hn,ht⟩ := ho
  have he := U.eventually_and ((hu.small_or_compl_small _).resolve_left hn)
    (pairedRow_generator hk hp h.system hu ht)
  have ha : U.Eventually fun j => (j,p n+1) ∈ G (finStep (k l) (p n+1)) := by
    refine U.eventually_mono he fun j hj => h.nested l hl j hj.1 ?_ n
    have hj' : finStep (k j) (p n+1) ≤ finStep (k s) (p n+1) :=
      (h.system.generates _).le (rowArray_regular hk) hj.2
    exact (hg.le_iff_le.mp ((finStep_strictMono_base _).le_iff_le.mp hj')).trans_lt
      (hst.trans_le htl)
  refine ⟨l,hl,h.system.transitive _ (s,p n+1) ?_⟩
  have hz := hu.pushforward (fun j => (j,p n+1))
  apply ((h.system.closed _).subset : pcfClosure (rowArray k)
    (G (finStep (k l) (p n+1))) ⊆ _)
  exact ⟨_,hz,fun hx => (hz.small_iff_not_eventually _).mp hx ha,
    (raw_height_iff hk hp hu (fun _ => p n) _).mpr ht⟩

end InfinitaryCombinatorics.PCF
