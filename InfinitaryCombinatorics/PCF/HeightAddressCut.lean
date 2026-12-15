import InfinitaryCombinatorics.PCF.HeightAddressLaw

/-!
# Reading the exact terminal address of each active entry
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
structure GuardedNames (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (G : ℕ → Set (Point δ))
    (W : Point δ × ℕ → Ideal (Point δ)) (y : Point δ × ℕ → Point δ) : Prop where
  realized : ∀ x ∈ packetIndex G univ,
    y x ∈ floorImage k B R i ∧ horizontalRow k 0 (y x) < τ ∧
    rowArray k x ≤ horizontalRow k 0 (y x) ∧
    HasTrueCofinality (frame (horizontalRow k 0) (W x)) (length (horizontalRow k 0 (y x)))

theorem GuardedEdge.names (h : GuardedEdge k B R i τ q G l Z)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hq : FloorSchedule q)
    (hn : ¬ OnOneFloor k B R i τ) (hW : GuardedReadout k B R i q G W) :
    ∃ y, GuardedNames k B R i τ G W y := by
  classical
  letI : Nonempty (Point δ) := ⟨i⟩
  obtain ⟨c,hc,_⟩ := h.test W hW
  have aux (x) (hx : x ∈ packetIndex G univ) : ∃ t,
      t ∈ floorImage k B R i ∧ horizontalRow k 0 t < τ ∧
      rowArray k x ≤ horizontalRow k 0 t ∧
      HasTrueCofinality (frame (horizontalRow k 0) (W x)) (length (horizontalRow k 0 t)) := by
    obtain ⟨n,_,s,hs,rfl⟩ := mem_iUnion₂.mp hx
    obtain ⟨hv,ha⟩ := hW.entry n s hs
    obtain ⟨ht,hle,hr⟩ := hc (s,n+1)
    have hlt := lt_of_le_of_ne hle fun heq => hn ⟨q n,_,hv,heq ▸ ht⟩
    obtain ⟨t,he⟩ := hr hlt
    have hv' : HasTrueCofinality (frame (horizontalRow k 0) (W (s,n+1)))
        (length (horizontalRow k 0 t)) := he.symm ▸ ht
    have hm := terminal_generator_large hk hp hB hv.ultra hv'
    refine ⟨t,mem_iUnion.mpr ⟨q n,_,hv,hv'⟩,he.trans_lt hlt,?_,hv'⟩
    exact pairedRow_le_of_generator hk hp hB hv.ultra ha
      ((W _).eventually_mono ((W _).eventually_and hv.sites hm)
        fun j hh => hB.transitive _ (j,0) hh.2 (hh.1.1.2 _ (hq.1 n)))
  choose! y hy using aux
  exact ⟨y,⟨hy⟩⟩

end InfinitaryCombinatorics.PCF
