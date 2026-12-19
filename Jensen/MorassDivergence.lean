import MorassLongChain

/-! # The first disagreement of two paths

All minima in this argument are taken in the model. At a limit row,
joint factorization identifies the two images as soon as their
coordinates agree at every earlier row.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ Stage.limit_unique (ctx : Stage Z D h) (jh : M.mem j h)
    (lim : M.IsLimitOrdinal j) (hp : Path_d D h p) (hq : Path_d D h q)
    (jy : Rd_entry_d j y p) (jz : Rd_entry_d j z q)
    (agree : ∀ i x a, M.mem i j → Rd_entry_d i x p → Rd_entry_d i a q → x = a) :
    y = z := by
  obtain ⟨i,ij⟩ := lim.2.1
  obtain ⟨x,ix⟩ := hp.get (ctx.down jh ij)
  obtain ⟨a,ia⟩ := hq.get (ctx.down jh ij)
  obtain ⟨_,m,xy⟩ := hp.edge ij ix jy
  obtain ⟨_,n,az⟩ := hq.edge ij ia jz
  obtain ⟨_,_,c⟩ := ctx.cell jh
  obtain ⟨k,kj,ik,v,B,t,f,g,b,e,l,r,u,s⟩ :=
    (ctx.row jh c).directed lim ij (ctx.entry jh c m) (ctx.entry jh c n)
  have mt : Map_d D k j t := ⟨kj,_,_,c,e⟩
  obtain ⟨_,_,d⟩ := ctx.mid jh ⟨ik,v,B,b,l⟩ mt m u xy
  obtain ⟨_,_,w⟩ := ctx.mid jh ⟨ik,v,B,b,r⟩ mt n s az
  obtain ⟨_,kx⟩ := hp.get (ctx.down jh kj)
  obtain ⟨_,ka⟩ := hq.get (ctx.down jh kj)
  have eq := (ctx.uniq jh ⟨t,mt,d⟩ (hp.edge kj kx jy)).trans
    ((agree _ _ _ kj kx ka).trans (ctx.uniq jh (hq.edge kj ka jz) ⟨t,mt,w⟩))
  exact ctx.value jh mt (eq ▸ d) w

theoremₛ Stage.diverge (ctx : Stage Z D h) (hp : Path_d D h p) (hq : Path_d D h q)
    (ne : p ≠ q) (ix : Rd_entry_d i x p) (ix' : Rd_entry_d i x q) :
    ∃ j k a y z, M.mem i j ∧ M.SuccessorOf j k ∧
      Rd_entry_d k a p ∧ Rd_entry_d k a q ∧ Rd_entry_d j y p ∧ Rd_entry_d j z q ∧ y ≠ z := by
  obtainₛ S, read := ⟪j ∈ h | ∃ y z, rd_entry0_sat_l(j,y,p) ∧
    rd_entry0_sat_l(j,z,q) ∧ ¬ Same_d(y,z)⟫
  have ex : ∃ j, M.mem j S := by
    apply Classical.byContradiction
    intro no
    exact ne (hp.ext Z hq fun j y z jy jz => Classical.byContradiction fun n =>
      no ⟨j,(read j).mpr ⟨hp.idx jy,y,z,jy,jz,n⟩⟩)
  obtain ⟨j,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ex
  obtain ⟨jh,y,z,jy,jz,d⟩ := (read j).mp m
  have agree : ∀ k a b, M.mem k j → Rd_entry_d k a p → Rd_entry_d k b q → a = b :=
    fun k a b kj ka kb => Classical.byContradiction fun e =>
      min _ ((read k).mpr ⟨hp.idx ka,a,b,ka,kb,e⟩) kj
  have ij : M.mem i j := by
    rcases ctx.ord.compare_eq_l Z.1 (hp.idx ix) jh with rfl|e|ji
    · exact (d ((hp.eq jy ix).trans (hq.eq ix' jz))).elim
    · exact e
    exact (d (ctx.uniq (hp.idx ix) (hp.edge ji jy ix) (hq.edge ji jz ix'))).elim
  rcases limit_or_next Z (ctx.ord.mem jh) ij with l|⟨k,s⟩
  · exact (d (ctx.limit_unique jh l hp hq jy jz agree)).elim
  have kj := s.predecessor_mem
  obtain ⟨a,ka⟩ := hp.get (ctx.down jh kj)
  obtain ⟨b,kb⟩ := hq.get (ctx.down jh kj)
  obtain rfl := agree k a b kj ka kb
  exact ⟨j,k,a,y,z,ij,s,ka,kb,jy,jz,d⟩

end InfinitaryCombinatorics.Jensen.Morass
