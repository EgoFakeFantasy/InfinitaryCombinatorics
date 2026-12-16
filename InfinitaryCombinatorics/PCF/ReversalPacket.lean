import InfinitaryCombinatorics.PCF.ReverseSelector

/-!
# One initial segment of jointly tested rows per site, with budget tending to infinity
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
structure ReversalPacket (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (E T : Set (Point δ)) (W : Point δ → Ideal (Point δ)) (s : ℕ → Point δ → Point δ)
    (i : Point δ) (U : Ideal (Point δ)) (m r : ℕ → ℕ) (f : ℕ → Cardinal.{u})
    (B : Point δ → ℕ) (z : Point δ → Point δ) : Prop where
  cut : CutLaw T i U
  increasing : ∀ t, t < m t
  fixed : ∀ t, DelayedReading k W s i U (m t) (r t) (f t)
  budget : HeightDiverges U B
  earlier : ∀ t < i, U.Eventually fun j => t < z j
  selected : U.Eventually fun j => z j ∈ E ∧ z j < j ∧
    ∀ t < B j, ReversalCell k G i s (m t) (r t) (z j) j

theorem LateCutKernel.packet (v : LateCutKernel k E T a W)
    (h : CutRowData k μ G C) (u : U ∈ HighContact k T b i)
    (hr : ∀ t, ∃ n ≥ t, ∃ r ν, DelayedReading k W s i U n r ν) :
    ∃ m r f B z, ReversalPacket k G E T W s i U m r f B z := by
  choose m hm r f hv using fun t => hr (t+1)
  have hcell (t : ℕ) := (hv t).cell h u.1 ((Nat.succ_pos t).trans_le (hm t)) v
  obtain ⟨B,hB,z,hz,h⟩ := v.selector u.1 u.2.1
    (fun t => ReversalCell k G i s (m t) (r t)) hcell
  exact ⟨m,r,f,B,z,u.1,hm,hv,hB,hz,h⟩

end InfinitaryCombinatorics.PCF
