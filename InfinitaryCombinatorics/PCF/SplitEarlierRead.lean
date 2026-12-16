import InfinitaryCombinatorics.PCF.SplitEarlierRow

/-!
# Reflect an endpoint obstruction to one earlier row of the unextended flattened product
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
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

theorem OrderedCutSpine.earlier_read (w : OrderedCutSpine k μ S i a R e x q B)
    (ha : ∀ j, ℵ₀ ≤ k j) (hk : K.IsUltrafilterDual)
    (hp : SplitLaw K (innerCutLaw x) (range e) q)
    (hs : ∀ j ∈ range e, RowScale (innerCutLaw x j) (s j))
    (h : SplitCutReadings K (innerCutLaw x) s Y F α z g' (k i) ν)
    (hn : ¬ (K.fubini (innerCutLaw x)).Eventually fun j => (g' j).cof < k j) :
    ∃ m < a+n,
      (K.Eventually fun j => HasTrueCofinality
        (frame (fun l => finStep (k l) (m+1)) (innerCutLaw x j))
        (length (endpointCofs (sectionOrd z) j))) ∧
      HasTrueCofinality (frame (fun l => finStep (k l) (m+1)) (K.fubini (innerCutLaw x)))
        (length ν) := by
  let P (m : ℕ) (j : Point δ) := HasTrueCofinality
    (frame (fun l => finStep (k l) (m+1)) (innerCutLaw x j))
    (length (endpointCofs (sectionOrd z) j))
  have hfail := (hk.eventually_or_eventually_not
    (fun j => (innerCutLaw x j).Eventually fun l => (g' l).cof < k l)).resolve_left hn
  have hw : K.Eventually fun j => ∃ m ∈ Finset.range (a+n), P m j := by
    apply K.eventually_mono (K.eventually_and hp.large (K.eventually_and hfail
      (K.eventually_and h.actual h.inner)))
    intro j hj
    obtain ⟨t,b,p⟩ := w.layers j hj.1
    exact p.earlier_true ha (hs j hj.1) (endpointCofs_regular _ j)
      ((sectionOrd_cof z j).symm.trans hj.2.2.1.1.symm)
      (hj.2.2.2 _ (hp.inner j hj.1) (fun _ ht => ht)).1 hj.2.1
  obtain ⟨m,hm,ht⟩ := hk.exists_eventually_of_finset_cover (P := P) (Finset.range (a+n)) hw
  refine ⟨m,Finset.mem_range.mp hm,ht,?_⟩
  have law : SplitLaw K (innerCutLaw x) {j ∈ range e | P m j} q :=
    ⟨hp.proper,K.eventually_and hp.large ht,
      fun j hj => hp.inner j hj.1,fun j hj => hp.cells j hj.1⟩
  have hr l := finStep_regular (ha l) m
  obtain ⟨Φ,hΦ⟩ := law.order (endpointCofs_regular (sectionOrd z)) hr (fun _ hj => hj.2)
  exact (hΦ.tcf hp.proper hp.proper_flat (endpointCofs_regular _) hr).mp
    (h.outer K hp.proper (fun _ hc => hc)).2

end InfinitaryCombinatorics.PCF
