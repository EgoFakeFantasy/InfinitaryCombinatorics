import SplitReply
import HullPreparation

/-! Uniform preparation of table readings and two-colour replies. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

/-- At the right endpoint, an active condition is simply a member
of the generic. The same selectors therefore give actual witnesses
for the obstruction table, even if it is rich only below p. -/
def Endpoint (ω b F T N H : M.Domain) : Prop :=
  ∀ γ D V, M.mem γ N → Entry_d M γ D F → Entry_d M γ V T →
    ∀ W K p J, Bits M W D V H K → M.mem p D → M.mem p N → RichRows M ω D V H p →
      Miller.Schedule M ω J → ∀ X m, Mstr_d M D V D N m → SplitMaster Z ω b D V N X m →
        ∀ U, Generic_d M D V D U → U m → U p →
          ∀ k, ∃ r, U r ∧ SplitTask_d M ω H V p X J k r

/-- One countable seed works at every member stage and on every
subinterval. The sets of tables and selectors can be large, but
only a fixed finite list of them is included as parameters. -/
theoremₛ reading_seed (hw : M.IsOmega ω) (sys : Row_system_d pairs δ F T b)
    (prod : M.IsCartesianProduct pairs W ω ω) (prod' : M.IsCartesianProduct pairs L W A)
    (power : M.IsPowerSetOf P L) (H : M.Domain) :
    ∃ E, M.CardinalLessOrEqual pairs E ω ∧
      ∀ χ I N, Hsub_d pairs ω χ I N → M.MemberSubset E N →
      ∀ w v, Hlift_d M ω δ F T b χ I N w v →
      ∀ J, M.mem J N → Check_graph_d M b J →
        (∀ i D, Entry_d M i D F → ∃ x, Entry_d M D x J) →
          Prepared Z ω b F T N P A ∧ Endpoint Z ω b F T N H := by
  obtain_dep ⟨t,C,graph,pt⟩ := check_exists_l M Z.1 (check_ind_l M zf) (check_ops_l M zf) b P
  obtainₛ Y,pw := ⟪𝒫(P)⟫
  have refl := ZF.exists_inclusionInjection zf pairs (show M.MemberSubset ω ω from fun _ h => h)
  obtain_dep ⟨E₁,s₁,h₁⟩ := add_four Z hw refl ω F T b
  obtain_dep ⟨E₂,s₂,h₂⟩ := add_four Z hw s₁ P C Y H
  obtain_dep ⟨κ,K,reg,lt,layer,cover⟩ := ZFC.h_cover_l pairs Z hw E₂
  have tr := ZF.h_transitive_l pairs zf layer
  have closed : PairClosed M K := fun _ _ _ hx hy xy => ZFC.h_kpair_l Z hw reg lt layer xy hx hy
  obtain ⟨e₁,pk,_,yk,hk⟩ := h₂ K (tr E₂ cover)
  obtain ⟨_,wk,fk,tk,bk⟩ := h₁ K e₁
  obtain_dep ⟨f,sel⟩ := name_selector Z readerSchema b K
  obtain_dep ⟨g,index⟩ := table_selector Z ω P K
  obtain_dep ⟨c,choose⟩ := name_selector Z setSchema b K
  obtain_dep ⟨d,pick⟩ := name_selector Z markSchema b K
  obtain_dep ⟨E,count,seed⟩ := add_four Z hw s₂ f g c d
  refine ⟨E,count,?_⟩
  intro χ I N hull inc w v lift J jn check total
  obtain ⟨en,nf,ng,nc,nd⟩ := seed N inc
  obtain ⟨e,pn,cn,_,hn⟩ := h₂ N en
  obtain ⟨_,wn,fn,tn,bn⟩ := h₁ N e
  obtain_dep ⟨z,empty,hz⟩ := hw.1.1
  have eq := Z.1.eq_of_same_members z b (fun x => iff_of_false (empty x) (sys.empty x))
  have hb : M.mem b ω := eq ▸ hz
  have left {α B} (an : M.mem α N) (hi : Entry_d M α B F) : Inside M K N B :=
    ⟨(trans_entry_l tr fk hi).2,hull_lookup Z hull sys.conditions.2.1 fn an hi⟩
  have right {α R} (an : M.mem α N) (hi : Entry_d M α R T) : Inside M K N R :=
    ⟨(trans_entry_l tr tk hi).2,hull_lookup Z hull sys.relations.2.1 tn an hi⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro α B R an hi hr sub
    exact read_row Z hull closed sel nf index ng (fun Q h => tr Y yk Q ((pw Q).mpr h))
      (sys.stages α B R hi hr) (left an hi) (right an hr) ⟨wk,wn⟩ ⟨bk,bn⟩ hb
      prod prod' sub power ⟨pn,C,t,cn,graph,pt⟩ lift
      ((sys.conditions.2.2 α).mpr ⟨B,hi⟩) an hi hr
  · intro α B R γ D V an gn hb' hr hd hv link
    obtain_dep ⟨x,dx⟩ := total γ D hd
    exact respond Z hull closed tr (sys.stages α B R hb' hr) (sys.stages γ D V hd hv).order link
      choose nc pick nd (left an hb') (right an hr) ⟨wk,wn⟩ (left gn hd) (right gn hv)
      ⟨(left gn hd).2,J,x,jn,check,dx⟩ (tr P pk) hb
  intro γ D V gn hd hv W' K' p J' bits hp np rich schedule X m master keep U gen gm gp k
  have fin := sys.stages γ D V hd hv
  have link := sys.links γ γ D V D V hd hv hd hv (fun _ h => h)
  have active : Active M D D V U p := ⟨hp,fun z hz pz => gen.upward p z gp hz pz⟩
  obtain_dep ⟨a,da⟩ := total γ D hd
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l fin.order zf gen
    (gen.upward p b gp fin.base (fin.top p hp))
  obtain_dep ⟨τ,name⟩ := gname_exists_l zf fin.base
  obtain_dep ⟨G,vg⟩ := name_value_l (R := V) (z := D) (U := U) name.1
  have filter := gname_value_l zf fin.order gen name vg e chk
  obtain_dep ⟨r,_,hr,_,task⟩ := split_advance Z hull closed tr fin fin.order link gen master gm
    e chk full inj filter (keep U gen gm e chk) choose nc pick nd (left gn hd) (right gn hv)
    ⟨wk,wn⟩ (left gn hd) (right gn hv) ⟨hk,hn⟩ ⟨(left gn hd).2,J,a,jn,check,da⟩
    rich hp bits active np (fin.order.refl p hp) schedule k
  exact ⟨r,hr.2 r hr.1 (fin.order.refl r hr.1),task⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
