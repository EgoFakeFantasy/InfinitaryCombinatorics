import MorassTwoCutEffect
import MorassTwoPauses

/-! # Synchronizing a block of resets with an existing projection

A reset is recognized by the rigid pause property of the
ordinary row. Every lift of a prescribed move at the bottom
projects correctly at such a step, for every compatible input.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}


set_predicate RigidRun_d / morassTwoRigidRun_m (V j k) in M :=
  ⟪∀ l, InRun_d(j,k,l) → ∀ h, Formula.satisfies_isSuccessor_iff(l,h) → Reset_d(V,h,l)⟫

set_predicate AgreesOnRun_d / morassTwoAgreesOnRun_m (U H j T L k) in M :=
  ⟪∀ V J, Formula.satisfies_isOrdinal_iff(J) → Diagram_d(V,J) → k ∈ J →
    Projects_d(U,V,H) → RigidRun_d(V,j,k) → Projects_d(T,V,L)⟫

theoremₛ Reset_d.zero_split (reset : Reset_d V k l) (st : Stage Z V J) (lj : M.mem l J)
    (ck : Cell_d V k a A) : ∃ e, (∀ x, ¬ M.mem x e) ∧ SplitIndex_d V k l a e := by
  obtain ⟨s,u,B,c,pause⟩ := reset
  obtain ⟨rfl,_⟩ := st.diag.1.eq (st.down lj s.predecessor_mem) ck c
  obtain ⟨e,m⟩ := split_index st lj s ck
  refine ⟨e,?_,m⟩
  obtain ⟨ea,g,y,leg,fix,ey,no⟩ := m
  intro x xe
  have eq := st.value lj leg (pause g x leg (fix _ xe) _ ea) ey
  exact no (eq ▸ ea)

theoremₛ RigidRun_d.earlier (run : RigidRun_d V j l) (kl : M.mem k l)
    (ol : M.IsOrdinal l) : RigidRun_d V j k :=
  fun _ h => run _ ⟨h.1,h.2.trans (.inr kl) ol⟩

theoremₛ PaddedMove_d.extend_run
    (pad : PaddedMove_d (pairs Z) κ E K T L k b i s q F N W R c t)
    (src : Tower_d (pairs Z) κ E K T L k b)
    (jl : M.mem j L) (pr : AgreesOnRun_d U H j T L k) :
    AgreesOnRun_d U H j W R L := by
  intro V J oj d lj view run
  have st : Stage Z V J := ⟨oj,d⟩
  have lk := src.2.2.2.2.2.1
  have kl := lk.predecessor_mem
  have kj := st.down lj kl
  have p := pr V J oj d kj view (run.earlier kl (oj.mem lj))
  obtain ⟨_,ck⟩ := src.2.2.2.2.2.2.2.1
  obtain ⟨_,vk⟩ := p.2.1 _ kl _ _ ck
  obtain ⟨_,_,vl⟩ := st.cell lj
  obtain ⟨_,zero,idx⟩ := (run _ ⟨jl,.inl rfl⟩ _ lk).zero_split st lj vk
  exact (pad.match_reset ⟨src,p⟩ st lj vl zero idx).2.2

end InfinitaryCombinatorics.Jensen.MorassTwo
