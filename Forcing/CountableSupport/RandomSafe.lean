import RandomProtection

/-! The root protects its prescribed finite batch while later columns may depend on the branch. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomTree
open RandomCode CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.Descriptive
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "aux" => Miller.Poset_d pairs w B R S
local_alias "order" => TreeFactor.TreeOrder_d (M := M) Laver.test w A T S
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "pool" => Pool_d pairs w S A B T D Q E J x k N I
local_alias "spaceD" => Arena_d pairs w A Q D
local_alias "playSeq" => Play pairs w S A T B R Q N I V o σ X H U p z
local_alias "fused" => Miller.Fusion M S H q
local_alias "schedule" => M.IsSetInjectionFromTo pairs σ N w
local_alias "prepared" => Ready M w S A T Q N

section
variable (I : kpair_convention_l.Interpretation M)

/-- Below each refinement there is a subcone with a fixed escaping
column. The column need not work on other branches of the tree. -/
set_predicate Secure_d / secure_m (w A T Q E J N x k q) in M using I :=
  ⟪∀ H ∈ N, H ∈ Q → ∀ r ∈ A, entry_sat_l(r,q,T) → ∃ s ∈ A, entry_sat_l(s,r,T) ∧
    ∃ j ∈ w, ∀ d ∈ A, entry_sat_l(d,s,T) → RandomCode.miss_sat_l(w,E,J,x,k,j,H,d)⟫

/-- A fixed batch of columns is protected already at the root. -/
set_predicate Keeps_d / keeps_m (w A T E J x k l H q) in M using I :=
  ⟪∀ r ∈ A, entry_sat_l(r,q,T) → RandomCode.shield_sat_l(w,E,J,x,k,l,H,r)⟫
end

theoremₛ secure (hw : M.IsOmega w) (m : aux) (trees : Trees M w S A T B)
    (space : spaceD) (bank : Stock_d M w A T Q) (good : pool)
    (inj : schedule) (prep : prepared) (run : playSeq) (f : fused) :
    Secure_d pairs w A T Q E J N x k q := by
  intro η en eq r hr rq
  have sub := ((trees.le r q).mp rq).2.2
  obtain_dep ⟨i,hi,ei⟩ := inj.1.2.2 η en
  obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨K,t,a,jk,ta,tr⟩ :=
    Miller.meets Z hw m run.run f (trees.sub r hr) sub j hj
  obtain_dep ⟨G,gj,g⟩ := run.labels j K jk
  obtain_dep ⟨y,h,hy,c⟩ := entry_tag Z g ta
  obtain_dep ⟨l,hl,le⟩ := (at_successor Z hw run ij jk gj hy c).2.2 η eq ei
  obtain_dep ⟨s,hs,nar⟩ := narrow Z hw m trees hr tr
  refine ⟨s,hs,(trees.le s r).mpr ⟨hs,hr,nar.1⟩,l,hl,?_⟩
  intro d hd ds
  have sd := ((trees.le d s).mp ds).2.2
  exact protect Z hw m trees space bank good inj prep run f jk gj g hy c en le hd
    (Miller.go sd (Miller.go nar.1 sub)) (fun v hv => nar.2 v (sd v hv))

theoremₛ keeps (hw : M.IsOmega w) (m : aux) (trees : Trees M w S A T B)
    (space : spaceD) (bank : Stock_d M w A T Q) (good : pool)
    (inj : schedule) (prep : prepared) (run : playSeq) (f : fused)
    (empty : ∀ a, ¬ M.mem a o) (c : Tag_d M z t p h)
    (en : M.mem η N) (flags : ∀ j, M.mem j l → ent j η h) :
    Keeps_d pairs w A T E J x k l η q := by
  obtain_dep ⟨L,v,il,start⟩ := run.run.start o empty
  obtain_dep ⟨F,fi,ff⟩ := run.labels o L il
  have hz := run.first F fi
  have tv := ((start t p).mp (tag_entry Z ff hz c)).1
  intro r hr rq j jl
  have sub := ((trees.le r q).mp rq).2.2
  apply protect Z hw m trees space bank good inj prep run f il fi ff hz c en (flags j jl) hr sub
  intro u hu
  obtain_dep ⟨s,b,sb,_,comp⟩ := Miller.locate Z hw m run.run f il (sub u hu)
  exact (((start s b).mp sb).1.trans tv.symm) ▸ comp

end RandomTree
end InfinitaryCombinatorics.CountableSupport
