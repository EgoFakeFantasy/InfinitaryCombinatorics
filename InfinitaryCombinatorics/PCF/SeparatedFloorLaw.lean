import InfinitaryCombinatorics.PCF.SlabEscapeWitness

/-!
# Escape through the anchor is preserved by the same law, not just its terminal name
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

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
theorem RowAnchor.depart (ha : RowAnchor μ B j Y)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hlt : τ < μ)
    (hs : C ⊆ R) (hpl : TracePlateau k μ B C w) (hy : CutLaw C i Y)
    (hF : FloorCover k B (terminalFloor k B R d) i τ F) (hj : MissFloor k B F j)
    (hv : HasTrueCofinality (frame (horizontalRow k 0) Y) (length (horizontalRow k 0 β)))
    (hb : horizontalRow k 0 β < k α) (hhi : k α < τ)
    (hrows : BlockRowsBelow k i τ m Y) :
    FloorDeparture k B R i τ d m α w Y β := by
  refine ⟨hy.enlarge (hpl.sub_floor hs),hv,?_,⟨hb,hhi⟩,?_⟩
  · intro ht
    obtain ⟨t,ht',he⟩ := hF.terminal_cap hk hp hB ht
    have he' := ha.terminal hk hw hB hpl hy (hb.trans (hhi.trans hlt))
      (terminal_generator_large hk hp hB hy.ultra hv)
    exact hj _ ht' (hB.transitive _ (β,0) he he')
  obtain ⟨σ,_,hv',a,hr⟩ := hrows
  obtain ⟨b,hb'⟩ := hj.rows hF.finite hk hw hB
  refine ⟨max a b,fun n hn => ?_⟩
  obtain ⟨s,hlo,hl,hle,hv''⟩ := hr n (max_le_iff.mp hn).1
  refine ⟨s,hlo,hle.trans_eq (unique_tcf _ hv' hv),hv'',fun ho => ?_⟩
  obtain ⟨t,ht,he⟩ := hF.mem_cap hk hp hB (x := (s,n+1)) ho
  exact hb' _ (max_le_iff.mp hn).2 t ht (hB.transitive _ (s,n+1) he
    (ha.at_value hk hp hB hy.ultra hv'' (hl.trans hlt)))

end InfinitaryCombinatorics.PCF
