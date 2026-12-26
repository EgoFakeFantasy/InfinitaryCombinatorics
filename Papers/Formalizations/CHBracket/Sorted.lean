import Formalizations.CHBracket.JointRead
import Mathlib.Data.Nat.Nth

/-!
# Ordering the occurrences of each protected coordinate

The first bit of a real occurs before its second bit, and so on.
Thus a prefix-preserving iterated map on the interleaving lifts to a
chart with the required fibrewise Lipschitz property.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

def Tame (J : Z → Z) := ∀ n a b, Close n a b → Close n (J a) (J b)

namespace Coordinates
variable [OrderBot Λ] (K : Coordinates Λ)

def Sorted := ∀ i : K.tail, StrictMono (fun n => K.code.symm (i,n))

theorem sort : ∃ L : Coordinates Λ, L.Sorted ∧ L.support = K.support := by
  let B (i : K.tail) := {n | K.schedule n = i}
  have inf (i) : Infinite (B i) := by
    let g (n : ℕ) : B i := ⟨K.code.symm (i,n),by simp [B,schedule]⟩
    exact Infinite.of_injective g (fun _ _ e =>
      congrArg Prod.snd (K.code.symm.injective (congrArg Subtype.val e)))
  let s (i) : ℕ ≃o B i := @Nat.Subtype.orderIsoOfNat (B i) (inf i)
  let f (a : K.tail × ℕ) := (s a.1 a.2).val
  have key (i n) : K.schedule (f (i,n)) = i := (s i n).property
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨i,m⟩ ⟨j,n⟩ e
      have eq := (key i m).symm.trans ((congrArg K.schedule e).trans (key j n))
      subst j
      exact Prod.ext rfl ((s i).injective (Subtype.ext e))
    intro n
    let t : B (K.schedule n) := ⟨n,rfl⟩
    obtain ⟨m,h⟩ := (s _).surjective t
    exact ⟨(K.schedule n,m),congrArg Subtype.val h⟩
  let L : Coordinates Λ := ⟨K.tail,K.omit_first,(Equiv.ofBijective f bij).symm⟩
  exact ⟨L,fun i => (Subtype.strictMono_coe _).comp (s i).strictMono,rfl⟩

theorem lift_chart (sort : K.Sorted) {J : Z → Z} (it : Iterated K.schedule J)
    (lip : Tame J) : ChartMap (K.lift J) := by
  refine ⟨K.lift_tri it,?_⟩
  intro x y i n prev a
  let z := Function.update x i (y i)
  have ez : Same i z y := by
    intro j l
    rcases l.eq_or_lt with rfl|lt
    · exact Function.update_self _ _ _
    exact (Function.update_of_ne lt.ne _ _).trans (prev _ lt)
  rw [← (K.lift_tri it).apply ez]
  by_cases hi : i ∈ K.support
  · rcases mem_insert_iff.mp hi with rfl|hi
    · simp only [lift,head]
      apply (lip n _ _ _).1
      refine ⟨by change Agree n (x ⊥) (z ⊥); rwa [ez _ le_rfl],fun k _ => ?_⟩
      have ne : (K.schedule k).val ≠ ⊥ := fun e => K.omit_first (e ▸ (K.schedule k).property)
      change x (K.schedule k).val (K.code k).2 = z (K.schedule k).val (K.code k).2
      exact congrFun (Function.update_of_ne ne _ _).symm _
    let j : K.tail := ⟨i,hi⟩
    have ne : i ≠ ⊥ := fun e => K.omit_first (e ▸ hi)
    intro k hk
    unfold lift
    rw [K.tail_bit x _ j,K.tail_bit z _ j]
    let m := K.code.symm (j,k)
    have h : Close (m+1) (K.view x) (K.view z) := by
      refine ⟨fun t _ => congrFun (Function.update_of_ne ne.symm _ _).symm _,fun t ht => ?_⟩
      change x (K.schedule t).val (K.code t).2 = z (K.schedule t).val (K.code t).2
      by_cases e : (K.schedule t).val = i
      · have eq : K.schedule t = j := Subtype.ext e
        have le : K.code.symm (j,(K.code t).2) ≤ K.code.symm (j,k) := by
          rw [← eq,show K.code.symm (K.schedule t,(K.code t).2) = t from K.code.symm_apply_apply t,eq]
          exact Nat.le_of_lt_succ ht
        rw [e,ez _ le_rfl]
        exact a _ (lt_of_le_of_lt ((sort j).le_iff_le.mp le) hk)
      exact congrFun (Function.update_of_ne e _ _).symm _
    exact (lip (m+1) _ _ h).2 m (Nat.lt_succ_self _)
  simp only [lift,K.outside _ _ _ hi,ez i le_rfl]
  exact a

end Coordinates

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
