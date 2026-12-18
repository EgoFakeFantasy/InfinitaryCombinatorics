import RandomMaster

/-! Transfer decisions from arbitrary refinements back to the protected columns. -/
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

theoremₛ inherit_flags (hw : M.IsOmega w) (m : aux) (run : playSeq)
    (ij : M.mem i j) (il : ent i L H) (jk : ent j K H) (fi : ent i F U) (gj : ent j G U)
    (f : func F L V) (g : func G K V) (cy : M.mem y F) (cu : M.mem u G)
    (yc : Tag_d M y t a h) (uc : Tag_d M u s b d)
    (comp : M.MemberSubset s t ∨ M.MemberSubset t s) : M.MemberSubset h d := by
  have ta := tag_entry Z f cy yc
  have sb := tag_entry Z g cu uc
  have ts := (follows Z hw m run ij il jk ta sb comp).1
  obtain_dep ⟨v,hv,r,p',l,s',b',d',cv,code,rs,_,ld⟩ := run.back i j F G ij fi gj u cu
  obtain ⟨es,eb,ed⟩ := tag_eq code uc
  subst s' b' d'
  have rp := tag_entry Z f hv cv
  have fr := run.run.valid i L il
  have both := Miller.compare Z hw m (Miller.nodes Z m fr ta) (Miller.nodes Z m fr rp)
    (Miller.nodes Z m (run.run.valid j K jk) sb) ts rs
  have eq : t = r ∧ a = p' := by
    rcases both with tr | rt
    · exact fr.2 t a r p' ta rp tr
    obtain ⟨et,ea⟩ := fr.2 r p' t a rp ta rt
    exact ⟨et.symm,ea.symm⟩
  obtain ⟨et,ea⟩ := eq
  subst r p'
  exact unique_flags Z f hv cy cv yc ▸ ld

/-- Even if the digit was first decided off the chosen branch, its
dense set supplied a barrier on an earlier front. Move on past that
barrier and the installation level, and read it at a viable label. -/
theoremₛ protect (hw : M.IsOmega w) (m : aux) (trees : Trees M w S A T B)
    (space : spaceD) (bank : Stock_d M w A T Q) (good : pool)
    (inj : schedule) (prep : prepared) (run : playSeq) (f : fused)
    (il : ent i L H) (fi : ent i F U) (ff : func F L V)
    (hy : M.mem y F) (cy : Tag_d M y t a h) (hn : M.mem η N) (flag : ent j η h)
    (hr : M.mem r A) (rq : M.MemberSubset r q)
    (comp : ∀ s, M.mem s r → M.MemberSubset s t ∨ M.MemberSubset t s) :
    Miss_d pairs w E J x k j η r := by
  obtain_dep ⟨_,_,_,_,_,fh⟩ := data Z space (good y (run.sub i F fi y hy)).1 cy
  have hq := fh.output_mem_of_pairMember flag
  have dec := (bank η).mp hq
  intro n hn' nk nj v mark
  obtain_dep ⟨Y,yn,dense,digit⟩ := prep.digit η hq hn n hn'
  obtain_dep ⟨l,C,e,a',u,d,lc,ea,ur,eu,_,hd,dy,slice⟩ :=
    meet_dense Z hw m trees space good inj prep run f yn dense hr rq
  obtain_dep ⟨n',l',K,s,b,succ,il',ll',lk,sb,sr,us⟩ :=
    beyond Z hw m run f (trees.sub r hr) rq ur (run.run.seq.input_mem_of_pairMember il)
      (run.run.seq.input_mem_of_pairMember lc)
  obtain_dep ⟨G,gj,g⟩ := run.labels l' K lk
  obtain_dep ⟨z',h',hz,cz⟩ := entry_tag Z g sb
  have pos := good z' (run.sub l' G gj z' hz)
  obtain ⟨hb,ss,_,_⟩ := data Z space pos.1 cz
  have carry := inherit_flags Z hw m run il' il lk fi gj ff g hy hz cy cz (comp s sr)
  have safe := pos.2.2.1 s b h' cz j η (weaken carry flag)
  have nar := (at_successor Z hw run succ lk gj hz cz).1
  have sub := (follows Z hw m run ll' lc lk ea sb (.inr (Miller.go eu us))).2
  have bd := contained Z m (trees.sub b hb) (trees.sub d hd) nar (slice s (sub s ss) us)
    (fun a ha sa => slice a (sub a ha) (Miller.go us sa))
  obtain_dep ⟨v',val⟩ := digit d dy
  have move := dec.2.2.1
  have vb := move d hd b hb ((trees.le b d).mpr ⟨hb,hd,bd⟩) n v' val
  obtain_dep ⟨c,hc,cr,cb⟩ := cone_below Z hw m trees hr hb sr
    (fun u hu su => Laver.above Z hw m run.run f lk sb (rq u hu) su)
  have eq := dec.2.2.2 c hc n v v'
    (move r hr c hc ((trees.le c r).mpr ⟨hc,hr,cr.1⟩) n v mark)
    (move b hb c hc ((trees.le c b).mpr ⟨hc,hb,cb⟩) n v' vb)
  subst v'
  exact safe n hn' nk nj v vb

end RandomTree
end InfinitaryCombinatorics.CountableSupport
