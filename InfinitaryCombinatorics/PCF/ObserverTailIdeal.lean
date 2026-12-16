import InfinitaryCombinatorics.PCF.ObserverTopAlternatives

/-!
# Recover the top threshold from a genuine end law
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
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
  {ρ ξ : Cardinal.{u}} {γ : ℕ → Cardinal.{u}}
/-- The ideal of sets bounded on X. No closedness of X is imposed. -/
def observerEnd (X : Set (Point δ)) [Nonempty (Point δ)] : Ideal (Point δ) where
  Small P := ∃ t, ∀ j ∈ X, t < j → ¬ P j
  empty_small := ⟨Classical.arbitrary _,fun _ _ _ h => h⟩
  subset_small := by
    rintro _ _ ⟨t,h⟩ hs
    exact ⟨t,fun j hj hl hm => h j hj hl (hs _ hm)⟩
  union_small := by
    rintro _ _ ⟨t,h⟩ ⟨s,h'⟩
    refine ⟨max t s,?_⟩
    rintro j hj hm (ha|hb)
    · exact h j hj ((le_max_left _ _).trans_lt hm) ha
    exact h' j hj ((le_max_right _ _).trans_lt hm) hb

theorem observerEnd.proper [Nonempty (Point δ)] [NoMaxOrder (Point δ)] (hx : IsCofinal X) :
    (observerEnd X).IsProper := by
  rintro ⟨t,ht⟩
  obtain ⟨l,hl⟩ := exists_gt t
  obtain ⟨j,hj,hjl⟩ := hx l
  exact ht j hj (hl.trans_le hjl) trivial

theorem ObserverAtlas.top_value (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) :
    ∃ τ, ObserverValue G H τ := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨U,hU,hl⟩ := exists_ultrafilterDual_ideal_extending _
    (observerEnd.proper (stationary_isCofinal h.stationary))
  have hs : U.Eventually H :=
    hl _ ⟨Classical.arbitrary _,fun _ hj _ hn => hn hj⟩
  have he (l : Point δ) : U.Eventually fun j => l < j :=
    hl _ ⟨l,fun _ _ hj hn => hn hj⟩
  obtain ⟨τ,hτ,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) hU
  have ha := h.observer.system.readout_iff (rowArray_regular hk)
    (rowArray_progressive hk hp) (PeakReadings.point_size hk hp) hU.1 (fun j => (j,0)) |>.mp ht
  refine ⟨τ,hτ,?_,?_⟩
  · intro l hL
    by_contra hn
    exact hU.1.not_eventually_of_forall_not (fun j hj =>
      hn (h.observer.system.transitive _ (j,0) hj.2.2
        (h.observer.cover j (h.sub hj.1) l (h.sub hL) hj.2.1)))
      (U.eventually_and hs (U.eventually_and (he l) ha.1))
  intro ν hν
  by_contra hn
  exact hU.1.not_eventually_of_forall_not (fun j hj => hn ⟨j,hj.1,hj.2⟩)
    (U.eventually_and hs (ha.2 ν hν))

end InfinitaryCombinatorics.PCF
