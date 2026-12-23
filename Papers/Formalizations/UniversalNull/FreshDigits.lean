import Formalizations.UniversalNull.BitAgreement

/-! The new digit sequence disagrees on every positive condition
with every real from below the cut, even after a further complete
embedding of its upper algebra. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

variable {a b : ℕ → Q} {v : Q} {μ : Measure Bits}

def Digits.bin (c : Digits Q) : ℕ → Q :=
  fun m => c.val (Nat.unpair m).1 (Nat.unpair m).2

theorem Digits.bin_pair (c : Digits Q) (j n : ℕ) :
    c.bin (Nat.pair j n) = c.val j n := by
  simp only [Digits.bin,Nat.unpair_pair]

theorem Digits.bin_map (c : Digits Q) (i : CompleteLatticeHom Q R) :
    i ∘ c.bin = (c.up i).bin := rfl

theorem Digits.above_sep (c : Digits Q) (j n : ℕ) :
    c.val j n ⊓ c.above j n = ⊥ := by
  rw [above,inf_iSup_eq]
  apply bot_unique
  refine iSup_le fun m => ?_
  rw [inf_iSup_eq]
  exact iSup_le fun h => (c.sep j n m h.ne).le

theorem Digits.fresh {i : CompleteLatticeHom R Q} (c : Digits Q) (h : Often i c.above)
    {t : Q} (b : ℕ → R) (e : ∀ n, t ⊓ c.bin n = t ⊓ i (b n)) : t = ⊥ := by
  by_contra no
  obtain ⟨j,_,z,nz,g⟩ := h t no 0
  let r n := b (Nat.pair j n)
  have d (n) : t ⊓ c.val j n = t ⊓ i (r n) := by
    rw [← c.bin_pair]
    exact e _
  have l : z ≤ ⨆ n, r n := by
    refine (g 0).trans ((project_le i).mpr (inf_le_left.trans ?_))
    rw [← inf_top_eq t,← c.total j,inf_iSup_eq]
    exact iSup_le fun n => (d n).le.trans
      (inf_le_right.trans (OrderHomClass.mono i (le_iSup r n)))
  obtain ⟨n,k⟩ := compatible_piece nz l
  apply k
  apply bot_unique
  apply (inf_le_inf_right _ (g n)).trans
  rw [le_bot_iff,← project_cut,inf_right_comm,← d n,inf_assoc,c.above_sep,inf_bot_eq]
  exact bot_unique ((project_le i).mpr bot_le)

theorem pull_agree (i : CompleteLatticeHom Q R) {z : R} {x y : Q}
    (e : z ⊓ i x = z ⊓ i y) : project i z ⊓ x = project i z ⊓ y := by
  rw [← project_cut,← project_cut,e]

theorem Digits.pushed_fresh {i : CompleteLatticeHom R Q} (c : Digits Q)
    (h : Often i c.above) (k : CompleteLatticeHom Q W) (b : ℕ → R) :
    sameBits (k ∘ c.bin) (k ∘ i ∘ b) = ⊥ := by
  let v := sameBits (k ∘ c.bin) (k ∘ i ∘ b)
  have e : ∀ n, v ⊓ k (c.bin n) = v ⊓ k (i (b n)) :=
    le_sameBits.mp (le_refl v)
  have p := c.fresh h b (fun n => pull_agree k (e n))
  exact bot_unique ((le_map_project k v).trans_eq (by rw [p,BotHomClass.map_bot]))


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
