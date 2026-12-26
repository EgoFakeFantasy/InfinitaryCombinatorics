import StrongGuessRankMarks

/-! # The first missing marked rank

With bounded marks, the trimmed tail preserves exactly the
visible marked ranks. Its first missing marked rank therefore
gives a stable label. In the cofinal case all traces use the
default label.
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


set_predicate Stamp_d / stampGuess_m (ω P z A τ i) in M :=
  ⟪(Oc_acc_d(A,z) ∧ Formula.satisfies_extensionalEq_iff_eq(i,ω)) ∨
    (¬ Oc_acc_d(A,z) ∧ i ∈ P ∧ i ∉ τ ∧ ∀ j ∈ P, j ∈ i → j ∈ τ)⟫

theoremₛ rank_small (l : M.IsLimitOrdinal z) (c : Oc_club_d z C)
    (o : M.IsOrdinal κ) (co : Oc_acc_d P κ)
    (rank : Or_subset_rank_d (pairs Z) C τ r) (sub : M.MemberSubset τ κ)
    (pull : Pull_d C r P A) (n : ¬ Oc_acc_d A z) : M.mem τ κ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) rank.1 o with e|m|m
  · exact (n (pull_unbounded l c rank pull (e.symm ▸ co))).elim
  · exact m
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (sub _ m)).elim

theoremₛ stamp_exists (ctx : Context Z ω κ θ) (rows : Rows Z κ θ S F)
    (marks : RankMarks Z S F P H) (co : Oc_acc_d P κ) (sub : M.MemberSubset P κ)
    (f : Rd_entry_d z C F) (e : Rd_entry_d z A H)
    (rank : Or_subset_rank_d (pairs Z) C τ r) : ∃ i, M.mem i κ ∧ Stamp_d ω P z A τ i := by
  by_cases a : Oc_acc_d A z
  · exact ⟨ω,ctx.wk,.inl ⟨a,rfl⟩⟩
  have m := rank_small (rows.lim f) (rows.club f) rows.index co rank
    (rank_le Z rows.index (rows.short f) rank) (marks.pull f e rank) a
  obtainₛ B, read := ⟪i ∈ P | i ∉ τ⟫
  obtain ⟨j,jk,l,jp⟩ := co.2 _ m
  have jb := (read j).mpr ⟨jp,fun n =>
    KP.mem_irrefl_d (ZF.modelsKP Z) τ (rank.1.transitive _ n _ l)⟩
  obtain ⟨i,k,u⟩ := rows.index.least_eq_l Z.1
    (fun x n => sub x ((read _).mp n).1) ⟨j,jb⟩
  obtain ⟨ip,it⟩ := (read _).mp k
  refine ⟨i,sub _ ip,.inr ⟨a,ip,it,?_⟩⟩
  intro v p h
  apply Classical.byContradiction
  intro no
  rcases u v ((read v).mpr ⟨p,no⟩) with eq|b
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) v (eq ▸ h)
  exact KP.mem_irrefl_d (ZF.modelsKP Z) i ((rows.index.mem (sub _ ip)).transitive _ h _ b)

theoremₛ Stamp_d.unique (Z : M.Models ZF) (o : M.IsOrdinal κ) (sub : M.MemberSubset P κ)
    (h : Stamp_d ω P z A τ i) (g : Stamp_d ω P z A τ j) : i = j := by
  rcases h with ⟨a,e⟩|⟨n,b,c,d⟩
  · exact e.trans ((g.resolve_right (fun t => t.1 a)).2.symm)
  obtain ⟨_,u,v,w⟩ := g.resolve_left (fun t => n t.1)
  rcases o.compare_eq_l Z.1 (sub _ b) (sub _ u) with e|l|l
  · exact e
  · exact (c (w i b l)).elim
  exact (v (d j u l)).elim

theoremₛ Stamp_d.trace (rows : Rows Z κ θ S F)
    (marks : RankMarks Z S F P H) (trim : TrimGraph S F H G)
    (f : Rd_entry_d z C F) (e : Rd_entry_d z A H) (d : Rd_entry_d z D G)
    (m : M.mem y z) (a : Oc_acc_d D y) (g : Rd_entry_d y B F) (h : Rd_entry_d y V H)
    (r₁ : Or_subset_rank_d (pairs Z) C τ r) (r₂ : Or_subset_rank_d (pairs Z) B σ s)
    (p : Stamp_d ω P z A τ i) : Stamp_d ω P y V σ i := by
  have t := trim.read f e d
  have old := acc_mono t.sub a
  have cut := rows.trace f m old g
  obtain ⟨same,eq⟩ := t.invariant Z (rows.ord g) a (marks.trace f m old e h)
  rcases p with ⟨k,w⟩|⟨n,ip,b,u⟩
  · exact .inl ⟨same.mpr k,w⟩
  refine .inr ⟨fun k => n (same.mp k),ip,?_,?_⟩
  · intro l
    obtain ⟨x,k,v⟩ := r₂.2.1.2 _ l
    obtain ⟨_,j,q⟩ := r₁.2.1.1.1.2.2 x ((cut _).mp k).1
    exact b (or_subset_rank_restrict_l (pairs Z) Z (rows.ord g) cut r₁ r₂ q v ▸ j)
  intro j k l
  obtain ⟨x,_,v⟩ := r₁.2.1.2 _ (u j k l)
  have xa := (pull_mark Z r₁ (marks.pull f e r₁) v).mpr k
  have xb := marks.sub g h x ((eq n).symm ▸ xa)
  obtain ⟨_,b',q⟩ := r₂.2.1.1.1.2.2 x xb
  exact (or_subset_rank_restrict_l (pairs Z) Z (rows.ord g) cut r₁ r₂ v q).symm ▸ b'

end InfinitaryCombinatorics.Jensen.StrongGuessing
