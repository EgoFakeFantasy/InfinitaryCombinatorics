import InfinitaryCombinatorics.PCF.FloorImageRead

/-!
# No hidden support above the rightmost cut of the countable atlas
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
theorem FloorAtlas.rightmost_full (h : FloorAtlas k B R T i τ F)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hRE : R ⊆ E) (htop : PrefixTop k E i τ)
    (hg : StrictMono k) (hs : (k β).IsSingular)
    (hr : RightmostCut (horizontalRow k 0) (⋃ d, F d) τ β) :
    RightmostCut (horizontalRow k 0) (floorImage k B R i) τ β := by
  refine ⟨?_,fun j hj => (hr.active j hj).mono fun _ hy =>
    ⟨⟨h.sub_image hy.1.1,hy.1.2⟩,hy.2⟩⟩
  rintro ⟨V,hV,hx,hv⟩
  obtain ⟨g,hg'⟩ := h.raise_image hk hp hB
  have he : V.Eventually (floorImage k B R i ∩ Ici β : Set (Point δ)) :=
    (hV.small_or_compl_small _).resolve_left hx
  have hy : (V.pushforward g).Eventually ((⋃ d, F d) ∩ Ici β : Set (Point δ)) := by
    apply V.eventually_mono he
    intro j hj
    refine ⟨(hg' _ hj.1).1,mem_Ici.mpr (le_of_not_gt fun hl => ?_)⟩
    have hlo := (omegaStep_le (hg hl) hs).trans (hg.monotone (mem_Ici.mp hj.2))
    exact (Order.succ_lt_succ ((hlo.trans_lt (lt_omegaStep _)))).not_ge (hg' _ hj.1).2.2
  have hW := hV.pushforward g
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) hW
  have hon : OnSupport (horizontalRow k 0) ((⋃ d, F d) ∩ Ici β) ν :=
    ⟨_,hW,fun hn => (hW.small_iff_not_eventually _).mp hn hy,hν⟩
  have hlo := (h.read hk hp hRE htop (hon.mono inter_subset_left)).1
  have ht : V.Eventually fun j => (g j,0) ∈ B ν :=
    terminal_generator_large hk hp hB hW hν
  have hhi := terminal_le_of_mem hk hp hB hV hv
    (V.eventually_mono (V.eventually_and he ht) fun j hj =>
      hB.transitive _ (g j,0) hj.2 (hg' _ hj.1.1).2.1)
  exact hr.inactive (le_antisymm hlo hhi ▸ hon)

end InfinitaryCombinatorics.PCF
