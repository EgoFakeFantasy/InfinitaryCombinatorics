import StrongGuessRankMarks

/-! # Stable labels from a single marked rank

The label of a row records which of κ distinct markers occurs at
the chosen rank. Rows with no such marker get a fixed default.
Every proper trace of the trimmed row has the same marked set.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


theoremₛ RankMarks.single (m : RankMarks Z S F P H) (rows : Rows Z κ θ S F)
    (one : ∀ x, M.mem x P ↔ x = i) (e : Rd_entry_d z A H)
    (a : M.mem x A) (b : M.mem y A) : x = y := by
  obtain ⟨_,f⟩ := rows.get _ (m.key e)
  obtain ⟨_,_,_,r⟩ := rows.rank f
  have p := m.pull f e r
  obtain ⟨_,j,k,h⟩ := (p _).mp a
  obtain ⟨_,l,n,t⟩ := (p _).mp b
  obtain rfl := ((one _).mp k).trans ((one _).mp n).symm
  exact r.2.1.1.2 x y _ h t

theoremₛ RankMarks.single_stable (m : RankMarks Z S F P H) (rows : Rows Z κ θ S F)
    (one : ∀ x, M.mem x P ↔ x = i) (trim : TrimGraph S F H G) : Stable S G H := by
  refine ⟨m.toMarks.toTable,?_⟩
  intro z D y A B d k a e g
  obtain ⟨_,f⟩ := rows.get _ (m.key e)
  have t := trim.read f e d
  have old := acc_mono t.sub a
  apply (t.invariant Z ((rows.ord f).mem k) a (m.trace f k old e g)).2
  intro h
  obtain ⟨x,xz,xa⟩ := h.1
  obtain ⟨y,_,l,ya⟩ := h.2 _ xz
  exact KP.mem_irrefl_d (ZF.modelsKP Z) x ((m.single rows one e xa ya).symm ▸ l)

set_predicate Label_d / labelGuess_m (ω R A i) in M :=
  ⟪(∃ x ∈ A, rd_entry0_sat_l(i,x,R)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(i,ω) ∧ ¬ ∃ j, ∃ x ∈ A, rd_entry0_sat_l(j,x,R))⟫

theoremₛ label_unique (inj : M.IsSetInjectionFromTo (pairs Z) R κ W)
    (one : ∀ {x y}, M.mem x A → M.mem y A → x = y)
    (a : Label_d ω R A i) (b : Label_d ω R A j) : i = j := by
  rcases a with ⟨x,m,e⟩|⟨l,n⟩
  · rcases b with ⟨y,k,g⟩|⟨_,u⟩
    · obtain rfl := one m k
      exact inj.2 i j _ e g
    exact (u ⟨_,_,m,e⟩).elim
  rcases b with ⟨y,k,g⟩|⟨t,_⟩
  · exact (n ⟨_,_,k,g⟩).elim
  exact l.trans t.symm

theoremₛ marker_labels (ctx : Context Z ω κ θ) (stable : Stable S G H)
    (one : ∀ {z A x y}, Rd_entry_d z A H → M.mem x A → M.mem y A → x = y)
    (inj : M.IsSetInjectionFromTo (pairs Z) R κ W) :
    ∃ L, Stable S G L ∧ (∀ z i, Rd_entry_d z i L → M.mem i κ) ∧
      ∀ z A i x, Rd_entry_d z A H → M.mem x A → Rd_entry_d i x R → Rd_entry_d z i L := by
  let I := pairs Z
  obtainₛ (point) L, fn, read := ⟪z ∈ S ↦ i ∈ κ |
    ∃ A, rd_entry0_sat_l(z,A,H) ∧ Label_d(ω,R,A,i)⟫ using I
  case value =>
    intro z m
    obtain ⟨A,e⟩ := stable.get _ m
    have pick : ∃ i, M.mem i κ ∧ Label_d ω R A i := by
      by_cases h : ∃ j x, M.mem x A ∧ Rd_entry_d j x R
      · obtain ⟨j,x,k,b⟩ := h
        exact ⟨j,inj.1.input_mem_of_pairMember b,.inl ⟨x,k,b⟩⟩
      exact ⟨ω,ctx.wk,.inr ⟨rfl,h⟩⟩
    obtain ⟨i,k,p⟩ := pick
    refine ⟨i,k,⟨A,e,p⟩,?_⟩
    rintro j ⟨B,b,d⟩
    obtain rfl := stable.unique e b
    exact label_unique inj (one e) p d
  refine ⟨L,⟨table_of_function Z fn,?_⟩,fun _ _ e => fn.output_mem_of_pairMember e,
    fun _ _ _ x e m h => (read _ _).mpr ⟨stable.key e,_,e,.inl ⟨x,m,h⟩⟩⟩
  intro z D y i j f m a t u
  obtain ⟨A,e,p⟩ := ((read z i).mp t).2
  obtain ⟨B,b,q⟩ := ((read y j).mp u).2
  obtain rfl := stable.same f m a e b
  exact label_unique inj (one e) q p

end InfinitaryCombinatorics.Jensen.StrongGuessing
