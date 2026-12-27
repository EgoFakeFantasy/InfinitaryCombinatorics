import MorassTwoClockDescent

/-! # Internal cofinality at an intermediate clock point

Restrict the existing clock to the indices strictly below a limit.
Its range is cofinal in the chosen physical level. Cofinalities
are computed in the model, also for singular limit times.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

theoremₛ SlotClock_d.section_seq (clock : SlotClock_d C κ F ξ q p) (Z : M.Models ZF)
    (ok : M.IsOrdinal κ) (jb : Rd_entry_d j b p) (lim : M.IsLimitOrdinal j)
    (lb : M.IsLimitOrdinal b) :
    ∃ f, M.IsCofinalNondecreasingOrdinalSequence (pairs Z) f j b ∧
      ∀ i a, Rd_entry_d i a f ↔ M.mem i j ∧ Rd_entry_d i a p := by
  let I := pairs Z
  obtainₛ f, fn, read := ⟪i ∈ j ↦ a ∈ b | rd_entry0_sat_l(i,a,p)⟫ using I
  case total => exact fun _ ij => clock.1.get (ok.transitive _ (clock.1.fn.bound_l jb).1 _ ij)
  case unique => exact fun _ _ _ _ u v => clock.1.eq u v
  case bound => exact fun _ _ ij e => (clock.1.strict e jb).mp ij
  have bd i a (e : Rd_entry_d i a f) : M.mem a b :=
    (clock.1.strict ((read _ _).mp e).2 jb).mp ((read _ _).mp e).1
  have seq : M.IsOrdinalValuedSequence I f j :=
    ⟨⟨lim.1,fn.1,fn.2.1⟩,fun _ _ _ e => lb.1.mem (bd _ _ e)⟩
  obtainₛ R, ran := ⟪ranₛ(f)⟫ using I
  refine ⟨f,⟨lb,⟨seq,?_⟩,⟨lb.1,seq,R,ran,?_⟩,fun _ _ _ e => bd _ _ e⟩,read⟩
  · intro i _ h _ ih a u e v
    exact .inr ((clock.1.strict ((read _ _).mp e).2 ((read _ _).mp v).2).mp ih)
  intro r
  constructor
  · intro rb
    obtain ⟨i,ij,a,e,ra⟩ := clock.2.2.2.1 _ _ jb lim _ rb
    exact ⟨a,(ran _).mpr ⟨i,(read _ _).mpr ⟨ij,e⟩⟩,ra⟩
  rintro ⟨_,m,l⟩
  obtain ⟨_,e⟩ := (ran _).mp m
  exact lb.1.transitive _ (bd _ _ e) _ l

theoremₛ SlotClock_d.section_cf (clock : SlotClock_d C κ F ξ q p) (Z : M.Models ZF)
    (ok : M.IsOrdinal κ) (jb : Rd_entry_d j b p) (lim : M.IsLimitOrdinal j)
    (lb : M.IsLimitOrdinal b) (cf : M.IsCofinality (pairs Z) δ j) :
    M.IsCofinality (pairs Z) δ b := by
  obtain ⟨_,seq,_⟩ := clock.section_seq Z ok jb lim lb
  obtain ⟨_,c⟩ := ZF.cofinality_exists_l (pairs Z) Z lb
  exact (seq.cofinality_eq_lengthCofinality Z (pairs Z) cf c).symm ▸ c

end InfinitaryCombinatorics.Jensen.MorassTwo
