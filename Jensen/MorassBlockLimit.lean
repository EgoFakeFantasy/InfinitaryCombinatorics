import MorassBlock

/-! # A three-level step at a limit

Apply the simultaneous placement theorem once and keep the older
records exactly. The two successor indices receive no new labels.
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

theoremₛ RowDemand_d.ordinal (demand : RowDemand_d G h z) (Z : M.Models ZF) :
    M.IsOrdinal z := by
  rcases demand with c|⟨_,s,l,_⟩
  · exact c.1
  exact KP.successor_isOrdinal (ZF.modelsKP Z) l.1 s

theoremₛ Built_d.at_limit (b : Built_d κ G B D S h)
    (base : Base Z ω κ) (sys : ComparisonSystem_d κ θ B G)
    (lim : M.IsLimitOrdinal h) (hk : M.mem h κ) (depth : Depth_d h n) :
    ∃ E T, Built_d κ G B E T n ∧ Unchanged_d D S E T h := by
  obtain ⟨r,j,p,s,t⟩ := depth
  obtain ⟨branch,law,agree,z,zk,hz,demand⟩ := sys.2.1 _ hk lim
  obtain ⟨sites,rigid⟩ := b.sites Z
  have row : RowBase Z ω κ G D h S :=
    ⟨⟨b.stage Z,lim⟩,base,hk,b.2.2.1,b.2.2.2.1,
      b.book.prepared Z b.1 (base.ord.transitive _ hk) sys.1 branch,
      law,agree,sites,rigid,b.book.lifts.2,b.book.stall⟩
  obtain ⟨E,H,w,stage,width,st,put⟩ := row.place p s t zk demand
  obtain ⟨T,old,pos,le⟩ := record_at Z S h j H
  have same : Unchanged_d D S E T h := ⟨put.1.1,old⟩
  have jn := t.predecessor_mem
  have hn := stage.down (stage.down jn s.predecessor_mem) p.predecessor_mem
  refine ⟨E,T,⟨stage.ord,stage.diag,width,st,?_⟩,same⟩
  intro i in'
  have level (x k a) (d : Located_d T i x k a) : M.IsLimitOrdinal i := by
    rcases le _ _ _ _ d with e|ih
    · exact e.symm ▸ lim
    exact (b.book _ ih).2 _ _ _ ((old _ ih _ _ _).mp d)
  refine ⟨?_,level⟩
  intro il
  have ir : M.mem i r := by
    rcases pred_cases Z t in' with rfl|ij
    · exact (succ_nonlimit Z s il).elim
    rcases pred_cases Z s ij with rfl|ir
    · exact (succ_nonlimit Z p il).elim
    exact ir
  rcases pred_cases Z p ir with rfl|ih
  · exact ⟨r,j,z,H,w,jn,put.record p s hz (demand.ordinal Z) stage jn old pos⟩
  exact (same.keep b.1 b.book ih (stage.ord.transitive _ hn)).1 il

end InfinitaryCombinatorics.Jensen.Morass
