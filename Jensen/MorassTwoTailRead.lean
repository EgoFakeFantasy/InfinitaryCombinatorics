import MorassTwoTailTable

/-! # Reading old and new rows of the extended table

The index a has two descriptions. It is the last old row, with
its original registry, and the first rank of the tail. Keep both
descriptions so all composition arguments use the same row.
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


theoremₛ TailIndex.cases (idx : TailIndex Z H K i a b τ) (yk : M.mem y K) :
    M.mem y H ∨ ∃ k, M.mem i k ∧ Rd_entry_d k y τ := by
  have yb := (Le_d.pred Z idx.right).mp yk
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (idx.big.mem yk) idx.oa with rfl|ya|ay
  · exact .inl idx.left.predecessor_mem
  · exact .inl ((Le_d.pred Z idx.left).mpr (.inr ya))
  obtain ⟨k,p⟩ := idx.onto (.inr ay) yb
  exact .inr ⟨k,(idx.map.strict idx.start p).mpr ay,p⟩

theoremₛ TailIndex.out (idx : TailIndex Z H K i a b τ) (ik : M.mem i k)
    (p : Rd_entry_d k y τ) : ¬ M.mem y H :=
  fun yh => ((Le_d.pred Z idx.left).mp yh).not_lt Z idx.oa ((idx.map.strict idx.start p).mp ik)

structure TailTable (Z : M.Models ZF) (κ D H K i a t V b τ E : M.Domain) : Prop extends
    TailPlan Z κ D H K i a t V b τ where
  spec : NewTable_d D H i a t V τ E

namespace TailTable
variable (ctx : TailTable Z κ D H K i a t V b τ E)
include ctx

theoremₛ copy : Copies_d H D E := by
  intro y yh u A
  refine (ctx.spec _ _ _).trans ⟨?_,fun c => .inl ⟨yh,c⟩⟩
  rintro (⟨_,c⟩|⟨_,ik,q,_⟩)
  · exact c
  exact (ctx.idx.out ik q yh).elim

theoremₛ new_row (ik : M.mem i k) (q : Rd_entry_d k y τ) :
    Cell_d E y w B ↔ FreshRow_d D i a t V τ k w B := by
  refine (ctx.spec _ _ _).trans ⟨?_,fun c => .inr ⟨k,ik,q,c⟩⟩
  rintro (⟨yh,_⟩|⟨_,_,p,c⟩)
  · exact (ctx.idx.out ik q yh).elim
  obtain rfl := ctx.idx.injective q p
  exact c

theoremₛ table : Table_d E K := by
  constructor
  · intro y yk
    rcases ctx.idx.cases yk with yh|⟨_,ik,q⟩
    · obtain ⟨_,_,c⟩ := ctx.ins.cell yh
      exact ⟨_,_,(ctx.copy _ yh _ _).mpr c⟩
    obtain ⟨_,_,r⟩ := ctx.fresh q ik
    exact ⟨_,_,(ctx.new_row ik q).mpr r⟩
  intro y yk _ _ _ _ c d
  rcases ctx.idx.cases yk with yh|⟨_,ik,q⟩
  · exact ctx.ins.diag.1.eq yh ((ctx.copy _ yh _ _).mp c) ((ctx.copy _ yh _ _).mp d)
  exact ((ctx.new_row ik q).mp c).unique Z ((ctx.new_row ik q).mp d)

theoremₛ size : NarrowLevels_d E K κ := by
  intro y yk _ _ c
  rcases ctx.idx.cases yk with yh|⟨_,ik,q⟩
  · exact ctx.narrow _ yh _ _ ((ctx.copy _ yh _ _).mp c)
  obtain ⟨_,r⟩ := ((ctx.new_row ik q).mp c).1
  exact ctx.width (ctx.idx.map.fn.bound_l q).1 r

theoremₛ decode (ik : Le_d i k) (q : Rd_entry_d k y τ) (c : Cell_d E y w B) :
    ∃ S, CopyRank_d D i t V k S w := by
  rcases ik with rfl|ik
  · obtain rfl := ctx.idx.map.eq ctx.idx.start q
    obtain ⟨_,ca⟩ := ctx.ins.width
    obtain ⟨rfl,_⟩ := ctx.ins.diag.1.eq ctx.ins.last ca ((ctx.copy _ ctx.ins.last _ _).mp c)
    exact ctx.start
  exact ((ctx.new_row ik q).mp c).1

theoremₛ encode (ik : Le_d i k) (q : Rd_entry_d k y τ) (r : CopyRank_d D i t V k S w) :
    ∃ B, Cell_d E y w B := by
  obtain ⟨_,B,c⟩ := ctx.table.cell (ctx.idx.map.fn.bound_l q).2
  obtain ⟨_,s⟩ := ctx.decode ik q c
  exact ⟨B,(s.width r Z) ▸ c⟩

theoremₛ incoming (ik : M.mem i k) (q : Rd_entry_d k y τ) (c : Cell_d E y w B) :
    Rd_entry_d x g B ↔ Incoming_d D i a t V τ k x g :=
  ((ctx.new_row ik q).mp c).2.read Z

theoremₛ full (ij : Le_d i j) (jk : M.mem j k) (p : Rd_entry_d j x τ)
    (q : Rd_entry_d k y τ) : Map_d E x y g ↔ TailLeg_d D i t V j k g := by
  have ik := ij.inside ((ctx.idx.ja q).ord ctx.idx.oa) jk
  constructor
  · rintro ⟨_,_,_,c,e⟩
    exact (ctx.after p ij).mp ((ctx.incoming ik q c).mp e)
  intro h
  obtain ⟨_,_,c⟩ := ctx.table.cell (ctx.idx.map.fn.bound_l q).2
  exact ⟨(ctx.idx.map.strict p q).mp jk,_,_,c,(ctx.incoming ik q c).mpr ((ctx.after p ij).mpr h)⟩

theoremₛ bridge (xa : M.mem x a) (ik : M.mem i k) (q : Rd_entry_d k y τ) :
    Map_d E x y g ↔ AcrossTop_d D i a t V k x g := by
  constructor
  · rintro ⟨_,_,_,c,e⟩
    exact (ctx.before xa).mp ((ctx.incoming ik q c).mp e)
  intro h
  obtain ⟨_,_,c⟩ := ctx.table.cell (ctx.idx.map.fn.bound_l q).2
  exact ⟨ctx.below q ik (.inl h),_,_,c,(ctx.incoming ik q c).mpr (.inl h)⟩

theoremₛ lookup (yk : M.mem y K) (c : Cell_d E y w B) (xy : M.mem x y) :
    Rd_entry_d x g B ↔ Map_d E x y g := by
  refine ⟨fun e => ⟨xy,_,_,c,e⟩,?_⟩
  rintro ⟨_,_,_,r,e⟩
  obtain ⟨_,rfl⟩ := ctx.table.eq yk c r
  exact e

end TailTable

end InfinitaryCombinatorics.Jensen.MorassTwo
