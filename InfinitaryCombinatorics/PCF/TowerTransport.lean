import InfinitaryCombinatorics.PCF.TowerAddress

/-!
# Exact transfer to original terminal coordinates, including all tail laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
theorem TowerAddresses.support (p : TowerAddresses k b T S g)
    (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) :
    OnSupport (horizontalRow k 0) (g '' S) τ ↔ OnSupport b S τ := by
  have hr (i) : (horizontalRow k 0 i).IsRegular := rowArray_regular hk (i,0)
  have heq : (fun j : S => (horizontalRow k 0 ∘ g) j.val) = fun j : S => b j.val :=
    funext fun j => p.value j j.property
  rw [onSupport_image_local g hr S (fun i _ => (mk_set_le S).trans_lt
    ((hp _).trans (base_lt_horizontalRow k 0 (g i)))),
    ← possible_restrict_iff (a := horizontalRow k 0 ∘ g) (fun i => hr (g i)) S,
    ← possible_restrict_iff (fun i => (h.table.progressive hk hp i).1) S,heq]

/-- The product here is on the actual original terminal sites, not
an outer product of double readings. The law there is arbitrary. -/
theorem TowerAddresses.terminal (p : TowerAddresses k b T S g)
    (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (hU : CutLaw (g '' S) i U) :
    HasTrueCofinality (frame (horizontalRow k 0) U) (length (b i)) := by
  obtain ⟨w,hw⟩ := p.inverse
  have hb (j) := (h.table.progressive hk hp j).1
  have ht := (readout_tcf_iff (a := b) w hb (fun j => (h.table.progressive hk hp j).2)
    hU.ultra (b i)).mp (h.tail hk hp hG hq p.sub (p.pull hw hU))
  refine tcf_of_eventual_eq (fun j => hb (w j)) (fun j => rowArray_regular hk (j,0))
    hU.ultra.1 (hb i) (U.eventually_mono hU.sites ?_) ht
  rintro _ ⟨⟨j,hj,rfl⟩,_⟩
  exact (congrArg b (hw j hj)).trans (p.value _ hj).symm

theorem TowerAddresses.bounded (p : TowerAddresses k b T S g)
    (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (hi : i ∈ StrictLimitPoints S) :
    HasTrueCofinality
      (frame (horizontalRow k 0) (cutWindow (g '' S ∩ Iio i) i hi.1)) (length (b i)) := by
  obtain ⟨W,hW⟩ := prefix_cut_exists (show i ∈ StrictLimitPoints (g '' S) from
    (p.limits h.club).symm ▸ hi)
  apply tcf_of_all_extensions (fun j => rowArray_regular hk (j,0))
    (fun j => (hp j).trans (base_lt_horizontalRow k 0 j)) (cutWindow.positive hW hW.sites)
  intro Z hZ hz
  exact p.terminal h hk hp hG hq (cutWindow.law hZ hz Subset.rfl).1

end InfinitaryCombinatorics.PCF
