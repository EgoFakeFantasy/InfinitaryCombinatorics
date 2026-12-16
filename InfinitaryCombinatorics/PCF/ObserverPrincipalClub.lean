import InfinitaryCombinatorics.PCF.ObserverCapClosure

/-!
# Observer cuts carrying the actual terminal value of the original tower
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
/-- The bound on earlier self sites is a consequence of the original
tower's interleaving. It does not constrain the late input points. -/
structure ObserverCut (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E S H : Set (Point δ))
    (d : ℕ) (t i : Point δ) (τ : Cardinal.{u}) : Prop where
  atlas : ObserverAtlas k μ G E S H d
  start : t < i
  limit : i ∈ StrictLimitPoints H
  inside : CapturedInside k G E S H d t i
  below : τ < μ
  low : ∀ j ∈ H, j < i → horizontalRow k 0 j < k i
  terminal : ∀ U, CutLaw H i U →
    HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)

theorem ObserverAtlas.cuts (ha : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (h : RecurrentPrefixTower k μ G E Q T V b) (hq : Q ⊆ E)
    (haddr : TowerAddresses k b T A id) (hs : S ⊆ A) :
    ∃ t M, IsClub M ∧ ∀ i ∈ T ∩ M, ObserverCut k μ G E S H d t i (b i) := by
  obtain ⟨t,M,hM,hcut⟩ := ha.close_captures hd hu
  refine ⟨t,M,hM,?_⟩
  rintro i ⟨hi,hiM⟩
  obtain ⟨hti,hl,hcap⟩ := hcut i hiM
  refine ⟨ha,hti,hl,hcap,(h.table.active i (h.active hi)).below,?_,?_⟩
  · intro j hj hji
    have hx := hs (ha.sub hj)
    have heq : horizontalRow k 0 j = b j := haddr.value j hx
    exact heq.trans_lt (h.interleaved _ (haddr.sub hx) _ hi hji)
  intro U hU
  exact haddr.terminal h hk hp ha.observer.system hq
    (hU.enlarge fun j hj => ⟨j,hs (ha.sub hj),rfl⟩)

theorem ObserverCut.values (h : ObserverCut k μ G E S H d t i τ)
    (hk : ∀ j, ℵ₀ ≤ k j) :
    ∃ U, CutLaw H i U ∧ ∃ w : ℕ → Cardinal.{u},
      ∀ m, HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length (w m)) := by
  obtain ⟨U,hu⟩ := prefix_cut_exists h.limit
  choose w _ hw using fun m => ultra_tcf_indexed (a := pairedRow k (fun _ => m))
    (fun j => finStep_regular (hk j) m) hu.ultra
  exact ⟨U,hu,w,hw⟩

end InfinitaryCombinatorics.PCF
