import InfinitaryCombinatorics.PCF.DelayedReading

/-!
# Unbounded actual heights on every eligible outer law at the same cut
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
theorem LateCutKernel.reverse (v : LateCutKernel k E T a W)
    (h : CutRowData k μ G C) (q : TracePlateau k μ G E d)
    (hd : δ.IsRegular) (t : ActualAddressTable k μ T W s)
    (hi : i ∉ lateFront k E) (hs : ClosedAddresses s i)
    (u : U ∈ HighContact k T b i) (m : ℕ) :
    ∃ n ≥ m, ∃ r ν, DelayedReading k W s i U n r ν := by
  obtain ⟨w,hcf,τ,_,_,hh⟩ := u
  obtain ⟨n,hn,r,hr,ht⟩ := h.short_unbounded q hd (v.sum w) hcf hi (max m (max a b))
  obtain ⟨hm,hab⟩ := max_le_iff.mp hn
  obtain ⟨ha,hb⟩ := max_le_iff.mp hab
  obtain ⟨ν,_,hv,hl⟩ := hh n hb
  have hμ : finStep (k i) (r+1) < μ :=
    (finStep_lt_omegaStep _ _).trans ((Order.lt_succ _).trans (q.small_entry h hd (i,0)))
  have hu := t.used h v w ht hμ
  have hh' := h.reading (n+1)
  refine ⟨n,hm,r,ν,hr,hv,hl,ht,hh'.recover (hh'.compose (s n)) w.ultra v.ultra
    (U.eventually_mono hu fun _ hj => hj.1) ht,?_⟩
  apply U.eventually_mono (U.eventually_and w.sites hu)
  intro j hj
  have hgap := v.address_gap h t hj.1.1 ha hj.2.1 (hj.2.2.trans_lt hμ)
  exact ⟨hgap.1,hs n j hj.1.2,hgap.2,hj.2.1⟩

end InfinitaryCombinatorics.PCF
