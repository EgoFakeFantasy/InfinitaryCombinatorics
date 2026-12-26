import StrongGuessStamp
import StrongGuessSingularData

/-! # The internal table of stable missing ranks -/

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


open InfinitaryCombinatorics.Jensen.Morass (Few_d smaller)

structure Stamps (Z : M.Models ZF) (ω κ S F P H G L : M.Domain) : Prop extends Stable S G L where
  bound : ∀ {z i}, Rd_entry_d z i L → M.mem i κ
  read : ∀ {z C A τ r i}, Rd_entry_d z C F → Rd_entry_d z A H →
    Or_subset_rank_d (pairs Z) C τ r → Rd_entry_d z i L → Stamp_d ω P z A τ i

theoremₛ stamps (ctx : Context Z ω κ θ) (rows : Rows Z κ θ S F)
    (p : Sparse Z κ μ P f) (m : RankMarks Z S F P H) (cut : TrimGraph S F H G) :
    ∃ L, Stamps Z ω κ S F P H G L := by
  let I := pairs Z
  obtainₛ (point) L, fn, value := ⟪z ∈ S ↦ i ∈ κ |
    ∃ C A τ r, rd_entry0_sat_l(z,C,F) ∧ rd_entry0_sat_l(z,A,H) ∧
      Or_subset_rank_d(C,τ,r) ∧ Stamp_d(ω,P,z,A,τ,i)⟫ using I
  case value =>
    intro z k
    obtain ⟨C,e⟩ := rows.get _ k
    obtain ⟨A,h⟩ := m.get _ k
    obtain ⟨τ,r,_,q⟩ := rows.rank e
    obtain ⟨i,l,u⟩ := stamp_exists ctx rows m p.co p.sub e h q
    refine ⟨i,l,⟨C,A,τ,r,e,h,q,u⟩,?_⟩
    rintro j ⟨B,D,σ,s,g,b,t,v⟩
    obtain rfl := rows.unique e g
    obtain rfl := m.unique h b
    obtain ⟨rfl,rfl⟩ := rank_unique Z (rows.ord e) (rows.club e).1.1 q t
    exact Stamp_d.unique Z rows.index p.sub u v
  have read {z C A τ r i} (e : Rd_entry_d z C F) (h : Rd_entry_d z A H)
      (q : Or_subset_rank_d I C τ r) (d : Rd_entry_d z i L) : Stamp_d ω P z A τ i := by
    obtain ⟨B,D,σ,s,g,b,t,v⟩ := ((value _ _).mp d).2
    obtain rfl := rows.unique e g
    obtain rfl := m.unique h b
    obtain ⟨rfl,rfl⟩ := rank_unique Z (rows.ord e) (rows.club e).1.1 q t
    exact v
  have tbl := table_of_function Z fn
  refine ⟨L,⟨tbl,?_⟩,fun d => fn.output_mem_of_pairMember d,read⟩
  intro z D y i j d k a v u
  obtain ⟨_,e⟩ := rows.get _ (tbl.key v)
  obtain ⟨_,g⟩ := rows.get _ (tbl.key u)
  obtain ⟨_,h⟩ := m.get _ (tbl.key v)
  obtain ⟨_,b⟩ := m.get _ (tbl.key u)
  obtain ⟨_,_,_,q⟩ := rows.rank e
  obtain ⟨_,_,_,r⟩ := rows.rank g
  exact Stamp_d.unique Z rows.index p.sub (read g b r u)
    (Stamp_d.trace rows m cut e h d k a g b q r (read e h q v))

theoremₛ Stamps.high (st : Stamps Z ω κ S F P H G L) (rows : Rows Z κ θ S F)
    (p : Sparse Z κ μ P f) (m : RankMarks Z S F P H) (cut : TrimGraph S F H G)
    (cf : M.IsCofinality (pairs Z) ν z) (l : M.mem μ ν) (d : Rd_entry_d z D G)
    (v : Rd_entry_d z j L) : Few_d (pairs Z) κ D ∧ M.MemberSubset ν j := by
  obtain ⟨C,e⟩ := rows.get _ (st.key v)
  obtain ⟨A,h⟩ := m.get _ (st.key v)
  obtain ⟨τ,_,sub,q⟩ := rows.rank e
  have t := m.pull e h q
  have n := small_not_acc cf (fun _ b => (rows.club e).1.1 _ (m.sub e h _ b))
    ⟨μ,l,smaller Z (pull_size q t) p.size⟩
  have tk := rank_small (rows.lim e) (rows.club e) rows.index p.co q sub t n
  have few : Few_d (pairs Z) κ C := ⟨_,tk,_,q.2.1.1⟩
  have miss := ((st.read e h q v).resolve_left (fun b => n b.1)).2.2.1
  have le := cf_le_rank cf (rows.club e).1.1 (club_acc (rows.lim e) (rows.club e)) q
  refine ⟨few.sub (cut.read e h d).sub,?_⟩
  rcases rows.index.compare_eq_l Z.1 tk (st.bound v) with a|k|k
  · exact a ▸ le
  · exact fun _ b => (rows.index.mem (st.bound v)).transitive _ k _ (le _ b)
  exact (miss k).elim

end InfinitaryCombinatorics.Jensen.StrongGuessing
