import InfinitaryCombinatorics.PCF.TerminalTailPacket

/-!
# Threshold floors for the terminal input row

Membership is an actual vertical tail of generator hits, not
a restriction on the cofinality of the outer law.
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

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
def terminalFloor (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (d : ℕ) : Set (Point δ) :=
  {x ∈ R | ∀ n ≥ d, (x,n+1) ∈ B (horizontalRow k 0 x)}

theorem terminalFloor_mono (h : d ≤ n) : terminalFloor k B R d ⊆ terminalFloor k B R n :=
  fun _ hx => ⟨hx.1,fun a ha => hx.2 a (h.trans ha)⟩

theorem TracePlateau.sub_floor (h : TracePlateau k μ B C d) (hC : C ⊆ R) :
    C ⊆ terminalFloor k B R d :=
  fun _ hx => ⟨hC hx,h.tail _ hx⟩

def OnOneFloor (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) : Prop :=
  ∃ d, AtTail (horizontalRow k 0) (terminalFloor k B R d) i τ

theorem OnOneFloor.bounded (h : OnOneFloor k B R i τ)
    (hk : ∀ t, ℵ₀ ≤ k t) (hp : ∀ t, #(Point δ) < k t)
    (hB : JechSystem (rowArray k) B) :
    ∃ d W, CutLaw (terminalFloor k B R d) i W ∧
      HasTrueCofinality (frame (horizontalRow k 0) W) (length τ) ∧
      ∀ n ≥ d, ∀ ν, HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length ν) → ν ≤ τ := by
  obtain ⟨a,W,hw,hv⟩ := h
  refine ⟨a,W,hw,hv,fun n hn ν hν => ?_⟩
  have he := terminal_generator_large hk hp hB hw.ultra hv
  exact pairedRow_le_of_generator hk hp hB hw.ultra hν
    (W.eventually_mono (W.eventually_and hw.sites he)
      fun t ht => hB.transitive _ (t,0) ht.2 (ht.1.1.2 _ hn))

end InfinitaryCombinatorics.PCF
