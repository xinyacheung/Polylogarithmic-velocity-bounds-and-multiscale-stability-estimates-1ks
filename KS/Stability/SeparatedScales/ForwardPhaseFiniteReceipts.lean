import KS.Stability.SeparatedScales.ForwardPhaseMomentSound
namespace KS.Stability.ForwardPhase
open ShotIntBox RitzGram
set_option maxHeartbeats 0
set_option maxRecDepth 200000
private def lval0R2 : ℕ→ShotIntBox
  | 0=>⟨⟨170833688983704573667597,259918653613354⟩,⟨325706764253467756522507,259918653613354⟩⟩
  | 1=>⟨⟨613536577968900949183003,328441189334871⟩,⟨-43,328441189334870⟩⟩
  | 2=>⟨⟨170833688983704573667602,259898451717058⟩,⟨-325706764253467756522591,259898451717055⟩⟩
  | _=>whole 0
private def lval0R3 : ℕ→ShotIntBox
  | 0=>⟨⟨105408282751487109834367,171387623791637⟩,⟨204478444235281910866095,171387623791639⟩⟩
  | 1=>⟨⟨353113555697572069588452,214637924455946⟩,⟨190820145556773091844644,214637924455943⟩⟩
  | 2=>⟨⟨353113555697572069588459,214642520511917⟩,⟨-190820145556773091844729,214642520511911⟩⟩
  | 3=>⟨⟨105408282751487109834372,171371125288728⟩,⟨-204478444235281910866184,171371125288732⟩⟩
  | _=>whole 0
private def lval0R4 : ℕ→ShotIntBox
  | 0=>⟨⟨78618839426447396920707,127232925924065⟩,⟨149340659620595274527321,127232925924072⟩⟩
  | 1=>⟨⟨195820477610291689654044,173800603455386⟩,⟨175104942189741439084809,173800603455384⟩⟩
  | 2=>⟨⟨338663478211689699497280,191051985596016⟩,⟨-43,191051985596009⟩⟩
  | 3=>⟨⟨195820477610291689654048,173795776670797⟩,⟨-175104942189741439084894,173795776670799⟩⟩
  | 4=>⟨⟨78618839426447396920717,127221189450566⟩,⟨-149340659620595274527412,127221189450566⟩⟩
  | _=>whole 0
private def lval0R5 : ℕ→ShotIntBox
  | 0=>⟨⟨63095081687532227916216,101421238160085⟩,⟨117851876436794645929827,101421238160083⟩⟩
  | 1=>⟨⟨127493766001558670669516,135619761442887⟩,⟨139783658498193383511760,135619761442884⟩⟩
  | 2=>⟨⟨244412249571090067595113,145503506385201⟩,⟨85025933957977035996060,145503506385207⟩⟩
  | 3=>⟨⟨244412249571090067595116,145509165104634⟩,⟨-85025933957977035996144,145509165104632⟩⟩
  | 4=>⟨⟨127493766001558670669520,135612131619337⟩,⟨-139783658498193383511849,135612131619333⟩⟩
  | 5=>⟨⟨63095081687532227916223,101412910031535⟩,⟨-117851876436794645929920,101412910031538⟩⟩
  | _=>whole 0
private def lval0R6 : ℕ→ShotIntBox
  | 0=>⟨⟨52783162597016609428899,84108843389992⟩,⟨97406495982105471378525,84108843389990⟩⟩
  | 1=>⟨⟨93245162094618675343410,108506695225464⟩,⟨113648294149615949825653,108506695225461⟩⟩
  | 2=>⟨⟨169303149570377575999114,127984220203238⟩,⟨100663083149235605246455,127984220203236⟩⟩
  | 3=>⟨⟨226876289159465768385858,129368634646725⟩,⟨-45,129368634646725⟩⟩
  | 4=>⟨⟨169303149570377575999118,127984392790026⟩,⟨-100663083149235605246541,127984392790020⟩⟩
  | 5=>⟨⟨93245162094618675343417,108499565407143⟩,⟨-113648294149615949825741,108499565407140⟩⟩
  | 6=>⟨⟨52783162597016609428904,84102774539037⟩,⟨-97406495982105471378617,84102774539036⟩⟩
  | _=>whole 0
private def lval0R7 : ℕ→ShotIntBox
  | 0=>⟨⟨45396053740977319072349,71777120947304⟩,⟨83034431635037579555080,71777120947304⟩⟩
  | 1=>⟨⟨73189640952410284194351,89662519833078⟩,⟨95183521083346208278167,89662519833081⟩⟩
  | 2=>⟨⟨122907383428606657768410,108396258465343⟩,⟨94758734109458893571283,108396258465347⟩⟩
  | 3=>⟨⟨182710425532942591043496,107602168381979⟩,⟨46158064727683910138773,107602168381979⟩⟩
  | 4=>⟨⟨182710425532942591043498,107606998234403⟩,⟨-46158064727683910138860,107606998234404⟩⟩
  | 5=>⟨⟨122907383428606657768419,108393368213495⟩,⟨-94758734109458893571373,108393368213495⟩⟩
  | 6=>⟨⟨73189640952410284194363,89656683846663⟩,⟨-95183521083346208278259,89656683846669⟩⟩
  | 7=>⟨⟨45396053740977319072354,71772441219430⟩,⟨-83034431635037579555175,71772441219429⟩⟩
  | _=>whole 0
private def lval0R8 : ℕ→ShotIntBox
  | 0=>⟨⟨39832921661137638968974,62574740234127⟩,⟨72369831345629334288519,62574740234123⟩⟩
  | 1=>⟨⟨60119292339235212950648,76171472178255⟩,⟨81713078599812297011990,76171472178254⟩⟩
  | 2=>⟨⟨94290582729976719030543,91812217310084⟩,⟨84910622600757613227406,91812217310087⟩⟩
  | 3=>⟨⟨141782692791575050920546,99514793569355⟩,⟨63147212317821866706341,99514793569353⟩⟩
  | 4=>⟨⟨169347304645473845402023,96553493602325⟩,⟨-43,96553493602319⟩⟩
  | 5=>⟨⟨141782692791575050920548,99516459100415⟩,⟨-63147212317821866706428,99516459100412⟩⟩
  | 6=>⟨⟨94290582729976719030545,91808499686262⟩,⟨-84910622600757613227499,91808499686258⟩⟩
  | 7=>⟨⟨60119292339235212950651,76166853013847⟩,⟨-81713078599812297012082,76166853013846⟩⟩
  | 8=>⟨⟨39832921661137638968984,62570980917873⟩,⟨-72369831345629334288618,62570980917875⟩⟩
  | _=>whole 0
private def lval0R9 : ℕ→ShotIntBox
  | 0=>⟨⟨35488722184140786653229,55449324237098⟩,⟨64138208659169406131218,55449324237106⟩⟩
  | 1=>⟨⟨50956223372616738877721,66216620990525⟩,⟨71519141646423680266564,66216620990525⟩⟩
  | 2=>⟨⟨75637040114561408272740,78866584806321⟩,⟨75568299450062149537097,78866584806323⟩⟩
  | 3=>⟨⟨111246892843516300259862,88834811740186⟩,⟨66257585085222056183708,88834811740190⟩⟩
  | 4=>⟨⟨144599151893957762269981,84428964986616⟩,⟨28507902905512011699266,84428964986616⟩⟩
  | 5=>⟨⟨144599151893957762269985,84432854965044⟩,⟨-28507902905512011699356,84432854965042⟩⟩
  | 6=>⟨⟨111246892843516300259867,88834072189256⟩,⟨-66257585085222056183802,88834072189261⟩⟩
  | 7=>⟨⟨75637040114561408272742,78862923980231⟩,⟨-75568299450062149537192,78862923980233⟩⟩
  | 8=>⟨⟨50956223372616738877727,66212940517059⟩,⟨-71519141646423680266664,66212940517057⟩⟩
  | 9=>⟨⟨35488722184140786653235,55446254893619⟩,⟨-64138208659169406131316,55446254893621⟩⟩
  | _=>whole 0
private def lval0R10 : ℕ→ShotIntBox
  | 0=>⟨⟨32000928553785991010868,49771047306183⟩,⟨57590592410226708812063,49771047306185⟩⟩
  | 1=>⟨⟨44188496948672382907207,58540739035193⟩,⟨63557828205298889213150,58540739035194⟩⟩
  | 2=>⟨⟨62763181087686653396788,68783565393551⟩,⟨67568075216580460830651,68783565393546⟩⟩
  | 3=>⟨⟨89524236382864254673055,78480940771678⟩,⟨64004629196796321556895,78480940771674⟩⟩
  | 4=>⟨⟨119811952090181186174631,80479117129412⟩,⟨42605844903657938571483,80479117129408⟩⟩
  | 5=>⟨⟨134785617639485000776342,76619476894786⟩,⟨-46,76619476894780⟩⟩
  | 6=>⟨⟨119811952090181186174638,80481120913851⟩,⟨-42605844903657938571569,80481120913847⟩⟩
  | 7=>⟨⟨89524236382864254673058,78479148417819⟩,⟨-64004629196796321556988,78479148417815⟩⟩
  | 8=>⟨⟨62763181087686653396796,68780251897161⟩,⟨-67568075216580460830746,68780251897163⟩⟩
  | 9=>⟨⟨44188496948672382907213,58537771979609⟩,⟨-63557828205298889213248,58537771979608⟩⟩
  | 10=>⟨⟨32000928553785991010872,49768499080700⟩,⟨-57590592410226708812165,49768499080696⟩⟩
  | _=>whole 0
private def lval0R11 : ℕ→ShotIntBox
  | 0=>⟨⟨29138376402630448826740,45142209663793⟩,⟨52257399117639320419865,45142209663791⟩⟩
  | 1=>⟨⟨38991391878066041954977,52404976180722⟩,⟨57176752485457278624276,52404976180722⟩⟩
  | 2=>⟨⟨53440655890475325449507,60785566686239⟩,⟨60872636956095169353682,60785566686239⟩⟩
  | 3=>⟨⟨73942983660189068085396,69467116785780⟩,⟨60019057256356089031575,69467116785784⟩⟩
  | 4=>⟨⟨99123423136899884130249,74329048062195⟩,⟨48102560956165358139388,74329048062195⟩⟩
  | 5=>⟨⟨119187136646107515787347,69085702360605⟩,⟨19218056838655313951358,69085702360608⟩⟩
  | 6=>⟨⟨119187136646107515787354,69088823610039⟩,⟨-19218056838655313951446,69088823610040⟩⟩
  | 7=>⟨⟨99123423136899884130257,74329281519324⟩,⟨-48102560956165358139485,74329281519323⟩⟩
  | 8=>⟨⟨73942983660189068085402,69464975171842⟩,⟨-60019057256356089031672,69464975171842⟩⟩
  | 9=>⟨⟨53440655890475325449514,60782678693168⟩,⟨-60872636956095169353781,60782678693165⟩⟩
  | 10=>⟨⟨38991391878066041954984,52402550181213⟩,⟨-57176752485457278624370,52402550181211⟩⟩
  | 11=>⟨⟨29138376402630448826744,45140044584057⟩,⟨-52257399117639320419964,45140044584056⟩⟩
  | _=>whole 0
private def lval0R12 : ℕ→ShotIntBox
  | 0=>⟨⟨26746462383824209907696,41297756174720⟩,⟨47829045128036671053850,41297756174721⟩⟩
  | 1=>⟨⟨34878196590479406199385,47404591003896⟩,⟨51951854566149369441174,47404591003893⟩⟩
  | 2=>⟨⟨46422336029778062913325,54350229871361⟩,⟨55270953432033159913971,54350229871361⟩⟩
  | 3=>⟨⟨62486673449317314576651,61896155191715⟩,⟨55713455476461447335354,61896155191715⟩⟩
  | 4=>⟨⟨82896640797498922732058,67684340425884⟩,⟨49156760098181977898112,67684340425886⟩⟩
  | 5=>⟨⟨102911020178656871542266,67096889849143⟩,⟨30430110026742847099081,67096889849144⟩⟩
  | 6=>⟨⟨111841952041866202087726,63351471552675⟩,⟨-44,63351471552678⟩⟩
  | 7=>⟨⟨102911020178656871542270,67098844422768⟩,⟨-30430110026742847099171,67098844422771⟩⟩
  | 8=>⟨⟨82896640797498922732064,67683611705288⟩,⟨-49156760098181977898205,67683611705289⟩⟩
  | 9=>⟨⟨62486673449317314576657,61893993365962⟩,⟨-55713455476461447335444,61893993365961⟩⟩
  | 10=>⟨⟨46422336029778062913334,54347790410182⟩,⟨-55270953432033159914067,54347790410183⟩⟩
  | 11=>⟨⟨34878196590479406199390,47402527330254⟩,⟨-51951854566149369441275,47402527330253⟩⟩
  | 12=>⟨⟨26746462383824209907703,41295893646408⟩,⟨-47829045128036671053948,41295893646406⟩⟩
  | _=>whole 0
private def lval0 : Mode→ShotIntBox
  | (2,k)=>lval0R2 k
  | (3,k)=>lval0R3 k
  | (4,k)=>lval0R4 k
  | (5,k)=>lval0R5 k
  | (6,k)=>lval0R6 k
  | (7,k)=>lval0R7 k
  | (8,k)=>lval0R8 k
  | (9,k)=>lval0R9 k
  | (10,k)=>lval0R10 k
  | (11,k)=>lval0R11 k
  | (12,k)=>lval0R12 k
  | _=>whole 0
private theorem lc0_2_0: lb (2,0) 0 = lval0 (2,0):=by decide +kernel
private theorem lc0_2_1: lb (2,1) 0 = lval0 (2,1):=by decide +kernel
private theorem lc0_2_2: lb (2,2) 0 = lval0 (2,2):=by decide +kernel
private theorem lrow0_2 (k:Fin 3) : lb (2,k.val) 0 = lval0 (2,k.val):=by
  fin_cases k
  · exact lc0_2_0
  · exact lc0_2_1
  · exact lc0_2_2
private theorem lc0_3_0: lb (3,0) 0 = lval0 (3,0):=by decide +kernel
private theorem lc0_3_1: lb (3,1) 0 = lval0 (3,1):=by decide +kernel
private theorem lc0_3_2: lb (3,2) 0 = lval0 (3,2):=by decide +kernel
private theorem lc0_3_3: lb (3,3) 0 = lval0 (3,3):=by decide +kernel
private theorem lrow0_3 (k:Fin 4) : lb (3,k.val) 0 = lval0 (3,k.val):=by
  fin_cases k
  · exact lc0_3_0
  · exact lc0_3_1
  · exact lc0_3_2
  · exact lc0_3_3
private theorem lc0_4_0: lb (4,0) 0 = lval0 (4,0):=by decide +kernel
private theorem lc0_4_1: lb (4,1) 0 = lval0 (4,1):=by decide +kernel
private theorem lc0_4_2: lb (4,2) 0 = lval0 (4,2):=by decide +kernel
private theorem lc0_4_3: lb (4,3) 0 = lval0 (4,3):=by decide +kernel
private theorem lc0_4_4: lb (4,4) 0 = lval0 (4,4):=by decide +kernel
private theorem lrow0_4 (k:Fin 5) : lb (4,k.val) 0 = lval0 (4,k.val):=by
  fin_cases k
  · exact lc0_4_0
  · exact lc0_4_1
  · exact lc0_4_2
  · exact lc0_4_3
  · exact lc0_4_4
private theorem lc0_5_0: lb (5,0) 0 = lval0 (5,0):=by decide +kernel
private theorem lc0_5_1: lb (5,1) 0 = lval0 (5,1):=by decide +kernel
private theorem lc0_5_2: lb (5,2) 0 = lval0 (5,2):=by decide +kernel
private theorem lc0_5_3: lb (5,3) 0 = lval0 (5,3):=by decide +kernel
private theorem lc0_5_4: lb (5,4) 0 = lval0 (5,4):=by decide +kernel
private theorem lc0_5_5: lb (5,5) 0 = lval0 (5,5):=by decide +kernel
private theorem lrow0_5 (k:Fin 6) : lb (5,k.val) 0 = lval0 (5,k.val):=by
  fin_cases k
  · exact lc0_5_0
  · exact lc0_5_1
  · exact lc0_5_2
  · exact lc0_5_3
  · exact lc0_5_4
  · exact lc0_5_5
private theorem lc0_6_0: lb (6,0) 0 = lval0 (6,0):=by decide +kernel
private theorem lc0_6_1: lb (6,1) 0 = lval0 (6,1):=by decide +kernel
private theorem lc0_6_2: lb (6,2) 0 = lval0 (6,2):=by decide +kernel
private theorem lc0_6_3: lb (6,3) 0 = lval0 (6,3):=by decide +kernel
private theorem lc0_6_4: lb (6,4) 0 = lval0 (6,4):=by decide +kernel
private theorem lc0_6_5: lb (6,5) 0 = lval0 (6,5):=by decide +kernel
private theorem lc0_6_6: lb (6,6) 0 = lval0 (6,6):=by decide +kernel
private theorem lrow0_6 (k:Fin 7) : lb (6,k.val) 0 = lval0 (6,k.val):=by
  fin_cases k
  · exact lc0_6_0
  · exact lc0_6_1
  · exact lc0_6_2
  · exact lc0_6_3
  · exact lc0_6_4
  · exact lc0_6_5
  · exact lc0_6_6
private theorem lc0_7_0: lb (7,0) 0 = lval0 (7,0):=by decide +kernel
private theorem lc0_7_1: lb (7,1) 0 = lval0 (7,1):=by decide +kernel
private theorem lc0_7_2: lb (7,2) 0 = lval0 (7,2):=by decide +kernel
private theorem lc0_7_3: lb (7,3) 0 = lval0 (7,3):=by decide +kernel
private theorem lc0_7_4: lb (7,4) 0 = lval0 (7,4):=by decide +kernel
private theorem lc0_7_5: lb (7,5) 0 = lval0 (7,5):=by decide +kernel
private theorem lc0_7_6: lb (7,6) 0 = lval0 (7,6):=by decide +kernel
private theorem lc0_7_7: lb (7,7) 0 = lval0 (7,7):=by decide +kernel
private theorem lrow0_7 (k:Fin 8) : lb (7,k.val) 0 = lval0 (7,k.val):=by
  fin_cases k
  · exact lc0_7_0
  · exact lc0_7_1
  · exact lc0_7_2
  · exact lc0_7_3
  · exact lc0_7_4
  · exact lc0_7_5
  · exact lc0_7_6
  · exact lc0_7_7
private theorem lc0_8_0: lb (8,0) 0 = lval0 (8,0):=by decide +kernel
private theorem lc0_8_1: lb (8,1) 0 = lval0 (8,1):=by decide +kernel
private theorem lc0_8_2: lb (8,2) 0 = lval0 (8,2):=by decide +kernel
private theorem lc0_8_3: lb (8,3) 0 = lval0 (8,3):=by decide +kernel
private theorem lc0_8_4: lb (8,4) 0 = lval0 (8,4):=by decide +kernel
private theorem lc0_8_5: lb (8,5) 0 = lval0 (8,5):=by decide +kernel
private theorem lc0_8_6: lb (8,6) 0 = lval0 (8,6):=by decide +kernel
private theorem lc0_8_7: lb (8,7) 0 = lval0 (8,7):=by decide +kernel
private theorem lc0_8_8: lb (8,8) 0 = lval0 (8,8):=by decide +kernel
private theorem lrow0_8 (k:Fin 9) : lb (8,k.val) 0 = lval0 (8,k.val):=by
  fin_cases k
  · exact lc0_8_0
  · exact lc0_8_1
  · exact lc0_8_2
  · exact lc0_8_3
  · exact lc0_8_4
  · exact lc0_8_5
  · exact lc0_8_6
  · exact lc0_8_7
  · exact lc0_8_8
private theorem lc0_9_0: lb (9,0) 0 = lval0 (9,0):=by decide +kernel
private theorem lc0_9_1: lb (9,1) 0 = lval0 (9,1):=by decide +kernel
private theorem lc0_9_2: lb (9,2) 0 = lval0 (9,2):=by decide +kernel
private theorem lc0_9_3: lb (9,3) 0 = lval0 (9,3):=by decide +kernel
private theorem lc0_9_4: lb (9,4) 0 = lval0 (9,4):=by decide +kernel
private theorem lc0_9_5: lb (9,5) 0 = lval0 (9,5):=by decide +kernel
private theorem lc0_9_6: lb (9,6) 0 = lval0 (9,6):=by decide +kernel
private theorem lc0_9_7: lb (9,7) 0 = lval0 (9,7):=by decide +kernel
private theorem lc0_9_8: lb (9,8) 0 = lval0 (9,8):=by decide +kernel
private theorem lc0_9_9: lb (9,9) 0 = lval0 (9,9):=by decide +kernel
private theorem lrow0_9 (k:Fin 10) : lb (9,k.val) 0 = lval0 (9,k.val):=by
  fin_cases k
  · exact lc0_9_0
  · exact lc0_9_1
  · exact lc0_9_2
  · exact lc0_9_3
  · exact lc0_9_4
  · exact lc0_9_5
  · exact lc0_9_6
  · exact lc0_9_7
  · exact lc0_9_8
  · exact lc0_9_9
private theorem lc0_10_0: lb (10,0) 0 = lval0 (10,0):=by decide +kernel
private theorem lc0_10_1: lb (10,1) 0 = lval0 (10,1):=by decide +kernel
private theorem lc0_10_2: lb (10,2) 0 = lval0 (10,2):=by decide +kernel
private theorem lc0_10_3: lb (10,3) 0 = lval0 (10,3):=by decide +kernel
private theorem lc0_10_4: lb (10,4) 0 = lval0 (10,4):=by decide +kernel
private theorem lc0_10_5: lb (10,5) 0 = lval0 (10,5):=by decide +kernel
private theorem lc0_10_6: lb (10,6) 0 = lval0 (10,6):=by decide +kernel
private theorem lc0_10_7: lb (10,7) 0 = lval0 (10,7):=by decide +kernel
private theorem lc0_10_8: lb (10,8) 0 = lval0 (10,8):=by decide +kernel
private theorem lc0_10_9: lb (10,9) 0 = lval0 (10,9):=by decide +kernel
private theorem lc0_10_10: lb (10,10) 0 = lval0 (10,10):=by decide +kernel
private theorem lrow0_10 (k:Fin 11) : lb (10,k.val) 0 = lval0 (10,k.val):=by
  fin_cases k
  · exact lc0_10_0
  · exact lc0_10_1
  · exact lc0_10_2
  · exact lc0_10_3
  · exact lc0_10_4
  · exact lc0_10_5
  · exact lc0_10_6
  · exact lc0_10_7
  · exact lc0_10_8
  · exact lc0_10_9
  · exact lc0_10_10
private theorem lc0_11_0: lb (11,0) 0 = lval0 (11,0):=by decide +kernel
private theorem lc0_11_1: lb (11,1) 0 = lval0 (11,1):=by decide +kernel
private theorem lc0_11_2: lb (11,2) 0 = lval0 (11,2):=by decide +kernel
private theorem lc0_11_3: lb (11,3) 0 = lval0 (11,3):=by decide +kernel
private theorem lc0_11_4: lb (11,4) 0 = lval0 (11,4):=by decide +kernel
private theorem lc0_11_5: lb (11,5) 0 = lval0 (11,5):=by decide +kernel
private theorem lc0_11_6: lb (11,6) 0 = lval0 (11,6):=by decide +kernel
private theorem lc0_11_7: lb (11,7) 0 = lval0 (11,7):=by decide +kernel
private theorem lc0_11_8: lb (11,8) 0 = lval0 (11,8):=by decide +kernel
private theorem lc0_11_9: lb (11,9) 0 = lval0 (11,9):=by decide +kernel
private theorem lc0_11_10: lb (11,10) 0 = lval0 (11,10):=by decide +kernel
private theorem lc0_11_11: lb (11,11) 0 = lval0 (11,11):=by decide +kernel
private theorem lrow0_11 (k:Fin 12) : lb (11,k.val) 0 = lval0 (11,k.val):=by
  fin_cases k
  · exact lc0_11_0
  · exact lc0_11_1
  · exact lc0_11_2
  · exact lc0_11_3
  · exact lc0_11_4
  · exact lc0_11_5
  · exact lc0_11_6
  · exact lc0_11_7
  · exact lc0_11_8
  · exact lc0_11_9
  · exact lc0_11_10
  · exact lc0_11_11
private theorem lc0_12_0: lb (12,0) 0 = lval0 (12,0):=by decide +kernel
private theorem lc0_12_1: lb (12,1) 0 = lval0 (12,1):=by decide +kernel
private theorem lc0_12_2: lb (12,2) 0 = lval0 (12,2):=by decide +kernel
private theorem lc0_12_3: lb (12,3) 0 = lval0 (12,3):=by decide +kernel
private theorem lc0_12_4: lb (12,4) 0 = lval0 (12,4):=by decide +kernel
private theorem lc0_12_5: lb (12,5) 0 = lval0 (12,5):=by decide +kernel
private theorem lc0_12_6: lb (12,6) 0 = lval0 (12,6):=by decide +kernel
private theorem lc0_12_7: lb (12,7) 0 = lval0 (12,7):=by decide +kernel
private theorem lc0_12_8: lb (12,8) 0 = lval0 (12,8):=by decide +kernel
private theorem lc0_12_9: lb (12,9) 0 = lval0 (12,9):=by decide +kernel
private theorem lc0_12_10: lb (12,10) 0 = lval0 (12,10):=by decide +kernel
private theorem lc0_12_11: lb (12,11) 0 = lval0 (12,11):=by decide +kernel
private theorem lc0_12_12: lb (12,12) 0 = lval0 (12,12):=by decide +kernel
private theorem lrow0_12 (k:Fin 13) : lb (12,k.val) 0 = lval0 (12,k.val):=by
  fin_cases k
  · exact lc0_12_0
  · exact lc0_12_1
  · exact lc0_12_2
  · exact lc0_12_3
  · exact lc0_12_4
  · exact lc0_12_5
  · exact lc0_12_6
  · exact lc0_12_7
  · exact lc0_12_8
  · exact lc0_12_9
  · exact lc0_12_10
  · exact lc0_12_11
  · exact lc0_12_12
private theorem lcert0 (n k:ℕ) (lo:2≤n) (up:n≤12) (hk:k≤n):lb (n,k) 0=lval0 (n,k):=by
  interval_cases n
  · exact lrow0_2 ⟨k,by omega⟩
  · exact lrow0_3 ⟨k,by omega⟩
  · exact lrow0_4 ⟨k,by omega⟩
  · exact lrow0_5 ⟨k,by omega⟩
  · exact lrow0_6 ⟨k,by omega⟩
  · exact lrow0_7 ⟨k,by omega⟩
  · exact lrow0_8 ⟨k,by omega⟩
  · exact lrow0_9 ⟨k,by omega⟩
  · exact lrow0_10 ⟨k,by omega⟩
  · exact lrow0_11 ⟨k,by omega⟩
  · exact lrow0_12 ⟨k,by omega⟩
private def lval1R2 : ℕ→ShotIntBox
  | 0=>⟨⟨-105610160408239891825299,133615670500768⟩,⟨197826925512068333678328,133615670500771⟩⟩
  | 1=>⟨⟨444452495691553043893100,206112627175166⟩,⟨-50,206112627175165⟩⟩
  | 2=>⟨⟨-105610160408239891825296,133594810804878⟩,⟨-197826925512068333678420,133594810804874⟩⟩
  | _=>whole 0
private def lval1R3 : ℕ→ShotIntBox
  | 0=>⟨⟨-47228440613830521068165,55610571978294⟩,⟨70184858576332939860376,55610571978299⟩⟩
  | 1=>⟨⟨145473618534977793662548,104297630000354⟩,⟨179534218746608097031290,104297630000354⟩⟩
  | 2=>⟨⟨145473618534977793662555,104294268540759⟩,⟨-179534218746608097031385,104294268540763⟩⟩
  | 3=>⟨⟨-47228440613830521068164,55600787819415⟩,⟨-70184858576332939860480,55600787819417⟩⟩
  | _=>whole 0
private def lval1R4 : ℕ→ShotIntBox
  | 0=>⟨⟨-24911270745139551570896,29323202133153⟩,⟨36941740002135356308830,29323202133152⟩⟩
  | 1=>⟨⟨17517881038935194406183,63505111086126⟩,⟨104700962062197202570709,63505111086130⟩⟩
  | 2=>⟨⟨162240428493045831601359,87208069239968⟩,⟨-48,87208069239965⟩⟩
  | 3=>⟨⟨17517881038935194406185,63498355338594⟩,⟨-104700962062197202570805,63498355338598⟩⟩
  | 4=>⟨⟨-24911270745139551570892,29317851221525⟩,⟨-36941740002135356308930,29317851221521⟩⟩
  | _=>whole 0
private def lval1R5 : ℕ→ShotIntBox
  | 0=>⟨⟨-15274228461712598271203,18967513186917⟩,⟨23104005531692182693617,18967513186916⟩⟩
  | 1=>⟨⟨-3804213998721764263482,34817454470132⟩,⟨55378404859128823176188,34817454470132⟩⟩
  | 2=>⟨⟨79728773848903972498079,49410601504265⟩,⟨59109119604827895428614,49410601504264⟩⟩
  | 3=>⟨⟨79728773848903972498082,49411062025573⟩,⟨-59109119604827895428711,49411062025572⟩⟩
  | 4=>⟨⟨-3804213998721764263475,34812107176665⟩,⟨-55378404859128823176287,34812107176665⟩⟩
  | 5=>⟨⟨-15274228461712598271197,18964789860368⟩,⟨-23104005531692182693720,18964789860367⟩⟩
  | _=>whole 0
private def lval1R6 : ℕ→ShotIntBox
  | 0=>⟨⟨-10312642273867543838723,13202118134026⟩,⟨15887908069706958766797,13202118134019⟩⟩
  | 1=>⟨⟨-6180465698218170893177,21501371966764⟩,⟨32849158897334948543543,21501371966768⟩⟩
  | 2=>⟨⟨29479082627648196951837,36352228560605⟩,⟨51168246781422269822274,36352228560603⟩⟩
  | 3=>⟨⟨76332442098666504946894,43130217694719⟩,⟨-48,43130217694716⟩⟩
  | 4=>⟨⟨29479082627648196951839,36349750534097⟩,⟨-51168246781422269822370,36349750534098⟩⟩
  | 5=>⟨⟨-6180465698218170893175,21497991926631⟩,⟨-32849158897334948543641,21497991926630⟩⟩
  | 6=>⟨⟨-10312642273867543838718,13200648027350⟩,⟨-15887908069706958766902,13200648027347⟩⟩
  | _=>whole 0
private def lval1R7 : ℕ→ShotIntBox
  | 0=>⟨⟨-7429614725485486922757,9708333014044⟩,⟨11616327689509380110974,9708333014043⟩⟩
  | 1=>⟨⟨-5595378798260059405913,14036010646697⟩,⟨21521521784610853046079,14036010646692⟩⟩
  | 2=>⟨⟨9929694429382434493681,23716891147890⟩,⟨35614771416169186635814,23716891147894⟩⟩
  | 3=>⟨⟨47366607440106175741207,28906284337537⟩,⟨24818584203207449778391,28906284337533⟩⟩
  | 4=>⟨⟨47366607440106175741210,28907266066614⟩,⟨-24818584203207449778486,28907266066615⟩⟩
  | 5=>⟨⟨9929694429382434493685,23714274711593⟩,⟨-35614771416169186635914,23714274711592⟩⟩
  | 6=>⟨⟨-5595378798260059405909,14033763988690⟩,⟨-21521521784610853046179,14033763988683⟩⟩
  | 7=>⟨⟨-7429614725485486922753,9707432987275⟩,⟨-11616327689509380111080,9707432987275⟩⟩
  | _=>whole 0
private def lval1R8 : ℕ→ShotIntBox
  | 0=>⟨⟨-5607085731111442742739,7443128337770⟩,⟨8870074587588448128270,7443128337777⟩⟩
  | 1=>⟨⟨-4668781469748929354985,9808931884050⟩,⟨15141082315008656591858,9808931884055⟩⟩
  | 2=>⟨⟨2792102975382759131756,15577398204980⟩,⟨24600611753330999370441,15577398204984⟩⟩
  | 3=>⟨⟨24864593303643003652484,22927529525068⟩,⟨26966863619659661291520,22927529525071⟩⟩
  | 4=>⟨⟨43247383648043052977712,24867326439592⟩,⟨-50,24867326439593⟩⟩
  | 5=>⟨⟨24864593303643003652487,22926817234147⟩,⟨-26966863619659661291618,22926817234149⟩⟩
  | 6=>⟨⟨2792102975382759131760,15575374100912⟩,⟨-24600611753330999370538,15575374100915⟩⟩
  | 7=>⟨⟨-4668781469748929354981,9807565123099⟩,⟨-15141082315008656591961,9807565123105⟩⟩
  | 8=>⟨⟨-5607085731111442742736,7442496371064⟩,⟨-8870074587588448128378,7442496371067⟩⟩
  | _=>whole 0
private def lval1R9 : ℕ→ShotIntBox
  | 0=>⟨⟨-4381813161499821093095,5888923117320⟩,⟨6997337051145584226348,5888923117315⟩⟩
  | 1=>⟨⟨-3851493425889435974309,7438390641498⟩,⟨11215751849798739328419,7438390641492⟩⟩
  | 2=>⟨⟨103768708724339136656,11056983281652⟩,⟨17576572909625730591481,11056983281651⟩⟩
  | 3=>⟨⟨12422978740305292825653,17064959520958⟩,⟨22457550782645100819661,17064959520951⟩⟩
  | 4=>⟨⟨30561765645767829041219,18510862976619⟩,⟨12338796487123987481795,18510862976615⟩⟩
  | 5=>⟨⟨30561765645767829041224,18511727525417⟩,⟨-12338796487123987481892,18511727525414⟩⟩
  | 6=>⟨⟨12422978740305292825655,17063597751003⟩,⟨-22457550782645100819761,17063597750995⟩⟩
  | 7=>⟨⟨103768708724339136660,11055550383901⟩,⟨-17576572909625730591581,11055550383899⟩⟩
  | 8=>⟨⟨-3851493425889435974306,7437532681240⟩,⟨-11215751849798739328524,7437532681235⟩⟩
  | 9=>⟨⟨-4381813161499821093093,5888473558715⟩,⟨-6997337051145584226458,5888473558707⟩⟩
  | _=>whole 0
private def lval1R10 : ℕ→ShotIntBox
  | 0=>⟨⟨-3518537819655029010741,4774813048080⟩,⟨5662152614988415329335,4774813048076⟩⟩
  | 1=>⟨⟨-3195967848206856818911,5933810144318⟩,⟨8635228718697492780376,5933810144320⟩⟩
  | 2=>⟨⟨-921781925571880667719,8170606246977⟩,⟨13037858466336418978896,8170606246976⟩⟩
  | 3=>⟨⟨6114333141212638089454,12364966795388⟩,⟨17542409895807407247851,12364966795389⟩⟩
  | 4=>⟨⟨19225247601240576322264,15759622562621⟩,⟨15449201226886620802894,15759622562622⟩⟩
  | 5=>⟨⟨27595365767569584651201,15951551904453⟩,⟨-48,15951551904446⟩⟩
  | 6=>⟨⟨19225247601240576322266,15759546885027⟩,⟨-15449201226886620802990,15759546885022⟩⟩
  | 7=>⟨⟨6114333141212638089457,12363746598021⟩,⟨-17542409895807407247950,12363746598023⟩⟩
  | 8=>⟨⟨-921781925571880667714,8169487618240⟩,⟨-13037858466336418978995,8169487618241⟩⟩
  | 9=>⟨⟨-3195967848206856818908,5933288216158⟩,⟨-8635228718697492780477,5933288216155⟩⟩
  | 10=>⟨⟨-3518537819655029010738,4774485508799⟩,⟨-5662152614988415329443,4774485508800⟩⟩
  | _=>whole 0
private def lval1R11 : ℕ→ShotIntBox
  | 0=>⟨⟨-2887448831402522137002,3949319605126⟩,⟨4676346032020033616395,3949319605131⟩⟩
  | 1=>⟨⟨-2679876979096373234943,4831279570643⟩,⟨6850306456474226928681,4831279570648⟩⟩
  | 2=>⟨⟨-1284600961021459829258,6203359806774⟩,⟨9997072047726467246172,6203359806773⟩⟩
  | 3=>⟨⟨2917198081722881793111,9065169755859⟩,⟨13612341328201711220108,9065169755859⟩⟩
  | 4=>⟨⟨11571221867372687856797,12511767429253⟩,⟨14528423985261505894212,12511767429260⟩⟩
  | 5=>⟨⟨21097596151617054792165,12693487552694⟩,⟨6918124907090066513932,12693487552693⟩⟩
  | 6=>⟨⟨21097596151617054792170,12694162054987⟩,⟨-6918124907090066514028,12694162054989⟩⟩
  | 7=>⟨⟨11571221867372687856800,12511135710521⟩,⟨-14528423985261505894311,12511135710523⟩⟩
  | 8=>⟨⟨2917198081722881793115,9064204816387⟩,⟨-13612341328201711220208,9064204816391⟩⟩
  | 9=>⟨⟨-1284600961021459829254,6202517913402⟩,⟨-9997072047726467246275,6202517913401⟩⟩
  | 10=>⟨⟨-2679876979096373234939,4830975823037⟩,⟨-6850306456474226928786,4830975823038⟩⟩
  | 11=>⟨⟨-2887448831402522136997,3949064790106⟩,⟨-4676346032020033616504,3949064790109⟩⟩
  | _=>whole 0
private def lval1R12 : ℕ→ShotIntBox
  | 0=>⟨⟨-2412136374760570250418,3320789239102⟩,⟨3927622448322458406372,3320789239102⟩⟩
  | 1=>⟨⟨-2272471274553738986224,4006905068235⟩,⟨5565312514729136064864,4006905068230⟩⟩
  | 2=>⟨⟨-1370682706019135059903,4832029576954⟩,⟨7881983196605615275436,4832029576955⟩⟩
  | 3=>⟨⟨1257911666071353734657,6868316233565⟩,⟨10685007470905856501738,6868316233566⟩⟩
  | 4=>⟨⟨6878797471463828922517,9769884617528⟩,⟨12461274433008133695864,9769884617529⟩⟩
  | 5=>⟨⟨14797122036545614012215,11338650762997⟩,⟨9512881467132504019569,11338650762997⟩⟩
  | 6=>⟨⟨19068811143371142929705,11026234837409⟩,⟨-48,11026234837412⟩⟩
  | 7=>⟨⟨14797122036545614012216,11338784933195⟩,⟨-9512881467132504019668,11338784933194⟩⟩
  | 8=>⟨⟨6878797471463828922519,9769128435110⟩,⟨-12461274433008133695962,9769128435109⟩⟩
  | 9=>⟨⟨1257911666071353734662,6867586914183⟩,⟨-10685007470905856501838,6867586914182⟩⟩
  | 10=>⟨⟨-1370682706019135059899,4831439560949⟩,⟨-7881983196605615275538,4831439560949⟩⟩
  | 11=>⟨⟨-2272471274553738986221,4006683662595⟩,⟨-5565312514729136064973,4006683662590⟩⟩
  | 12=>⟨⟨-2412136374760570250414,3320585865341⟩,⟨-3927622448322458406482,3320585865343⟩⟩
  | _=>whole 0
private def lval1 : Mode→ShotIntBox
  | (2,k)=>lval1R2 k
  | (3,k)=>lval1R3 k
  | (4,k)=>lval1R4 k
  | (5,k)=>lval1R5 k
  | (6,k)=>lval1R6 k
  | (7,k)=>lval1R7 k
  | (8,k)=>lval1R8 k
  | (9,k)=>lval1R9 k
  | (10,k)=>lval1R10 k
  | (11,k)=>lval1R11 k
  | (12,k)=>lval1R12 k
  | _=>whole 0
private theorem lc1_2_0: lb (2,0) 1 = lval1 (2,0):=by decide +kernel
private theorem lc1_2_1: lb (2,1) 1 = lval1 (2,1):=by decide +kernel
private theorem lc1_2_2: lb (2,2) 1 = lval1 (2,2):=by decide +kernel
private theorem lrow1_2 (k:Fin 3) : lb (2,k.val) 1 = lval1 (2,k.val):=by
  fin_cases k
  · exact lc1_2_0
  · exact lc1_2_1
  · exact lc1_2_2
private theorem lc1_3_0: lb (3,0) 1 = lval1 (3,0):=by decide +kernel
private theorem lc1_3_1: lb (3,1) 1 = lval1 (3,1):=by decide +kernel
private theorem lc1_3_2: lb (3,2) 1 = lval1 (3,2):=by decide +kernel
private theorem lc1_3_3: lb (3,3) 1 = lval1 (3,3):=by decide +kernel
private theorem lrow1_3 (k:Fin 4) : lb (3,k.val) 1 = lval1 (3,k.val):=by
  fin_cases k
  · exact lc1_3_0
  · exact lc1_3_1
  · exact lc1_3_2
  · exact lc1_3_3
private theorem lc1_4_0: lb (4,0) 1 = lval1 (4,0):=by decide +kernel
private theorem lc1_4_1: lb (4,1) 1 = lval1 (4,1):=by decide +kernel
private theorem lc1_4_2: lb (4,2) 1 = lval1 (4,2):=by decide +kernel
private theorem lc1_4_3: lb (4,3) 1 = lval1 (4,3):=by decide +kernel
private theorem lc1_4_4: lb (4,4) 1 = lval1 (4,4):=by decide +kernel
private theorem lrow1_4 (k:Fin 5) : lb (4,k.val) 1 = lval1 (4,k.val):=by
  fin_cases k
  · exact lc1_4_0
  · exact lc1_4_1
  · exact lc1_4_2
  · exact lc1_4_3
  · exact lc1_4_4
private theorem lc1_5_0: lb (5,0) 1 = lval1 (5,0):=by decide +kernel
private theorem lc1_5_1: lb (5,1) 1 = lval1 (5,1):=by decide +kernel
private theorem lc1_5_2: lb (5,2) 1 = lval1 (5,2):=by decide +kernel
private theorem lc1_5_3: lb (5,3) 1 = lval1 (5,3):=by decide +kernel
private theorem lc1_5_4: lb (5,4) 1 = lval1 (5,4):=by decide +kernel
private theorem lc1_5_5: lb (5,5) 1 = lval1 (5,5):=by decide +kernel
private theorem lrow1_5 (k:Fin 6) : lb (5,k.val) 1 = lval1 (5,k.val):=by
  fin_cases k
  · exact lc1_5_0
  · exact lc1_5_1
  · exact lc1_5_2
  · exact lc1_5_3
  · exact lc1_5_4
  · exact lc1_5_5
private theorem lc1_6_0: lb (6,0) 1 = lval1 (6,0):=by decide +kernel
private theorem lc1_6_1: lb (6,1) 1 = lval1 (6,1):=by decide +kernel
private theorem lc1_6_2: lb (6,2) 1 = lval1 (6,2):=by decide +kernel
private theorem lc1_6_3: lb (6,3) 1 = lval1 (6,3):=by decide +kernel
private theorem lc1_6_4: lb (6,4) 1 = lval1 (6,4):=by decide +kernel
private theorem lc1_6_5: lb (6,5) 1 = lval1 (6,5):=by decide +kernel
private theorem lc1_6_6: lb (6,6) 1 = lval1 (6,6):=by decide +kernel
private theorem lrow1_6 (k:Fin 7) : lb (6,k.val) 1 = lval1 (6,k.val):=by
  fin_cases k
  · exact lc1_6_0
  · exact lc1_6_1
  · exact lc1_6_2
  · exact lc1_6_3
  · exact lc1_6_4
  · exact lc1_6_5
  · exact lc1_6_6
private theorem lc1_7_0: lb (7,0) 1 = lval1 (7,0):=by decide +kernel
private theorem lc1_7_1: lb (7,1) 1 = lval1 (7,1):=by decide +kernel
private theorem lc1_7_2: lb (7,2) 1 = lval1 (7,2):=by decide +kernel
private theorem lc1_7_3: lb (7,3) 1 = lval1 (7,3):=by decide +kernel
private theorem lc1_7_4: lb (7,4) 1 = lval1 (7,4):=by decide +kernel
private theorem lc1_7_5: lb (7,5) 1 = lval1 (7,5):=by decide +kernel
private theorem lc1_7_6: lb (7,6) 1 = lval1 (7,6):=by decide +kernel
private theorem lc1_7_7: lb (7,7) 1 = lval1 (7,7):=by decide +kernel
private theorem lrow1_7 (k:Fin 8) : lb (7,k.val) 1 = lval1 (7,k.val):=by
  fin_cases k
  · exact lc1_7_0
  · exact lc1_7_1
  · exact lc1_7_2
  · exact lc1_7_3
  · exact lc1_7_4
  · exact lc1_7_5
  · exact lc1_7_6
  · exact lc1_7_7
private theorem lc1_8_0: lb (8,0) 1 = lval1 (8,0):=by decide +kernel
private theorem lc1_8_1: lb (8,1) 1 = lval1 (8,1):=by decide +kernel
private theorem lc1_8_2: lb (8,2) 1 = lval1 (8,2):=by decide +kernel
private theorem lc1_8_3: lb (8,3) 1 = lval1 (8,3):=by decide +kernel
private theorem lc1_8_4: lb (8,4) 1 = lval1 (8,4):=by decide +kernel
private theorem lc1_8_5: lb (8,5) 1 = lval1 (8,5):=by decide +kernel
private theorem lc1_8_6: lb (8,6) 1 = lval1 (8,6):=by decide +kernel
private theorem lc1_8_7: lb (8,7) 1 = lval1 (8,7):=by decide +kernel
private theorem lc1_8_8: lb (8,8) 1 = lval1 (8,8):=by decide +kernel
private theorem lrow1_8 (k:Fin 9) : lb (8,k.val) 1 = lval1 (8,k.val):=by
  fin_cases k
  · exact lc1_8_0
  · exact lc1_8_1
  · exact lc1_8_2
  · exact lc1_8_3
  · exact lc1_8_4
  · exact lc1_8_5
  · exact lc1_8_6
  · exact lc1_8_7
  · exact lc1_8_8
private theorem lc1_9_0: lb (9,0) 1 = lval1 (9,0):=by decide +kernel
private theorem lc1_9_1: lb (9,1) 1 = lval1 (9,1):=by decide +kernel
private theorem lc1_9_2: lb (9,2) 1 = lval1 (9,2):=by decide +kernel
private theorem lc1_9_3: lb (9,3) 1 = lval1 (9,3):=by decide +kernel
private theorem lc1_9_4: lb (9,4) 1 = lval1 (9,4):=by decide +kernel
private theorem lc1_9_5: lb (9,5) 1 = lval1 (9,5):=by decide +kernel
private theorem lc1_9_6: lb (9,6) 1 = lval1 (9,6):=by decide +kernel
private theorem lc1_9_7: lb (9,7) 1 = lval1 (9,7):=by decide +kernel
private theorem lc1_9_8: lb (9,8) 1 = lval1 (9,8):=by decide +kernel
private theorem lc1_9_9: lb (9,9) 1 = lval1 (9,9):=by decide +kernel
private theorem lrow1_9 (k:Fin 10) : lb (9,k.val) 1 = lval1 (9,k.val):=by
  fin_cases k
  · exact lc1_9_0
  · exact lc1_9_1
  · exact lc1_9_2
  · exact lc1_9_3
  · exact lc1_9_4
  · exact lc1_9_5
  · exact lc1_9_6
  · exact lc1_9_7
  · exact lc1_9_8
  · exact lc1_9_9
private theorem lc1_10_0: lb (10,0) 1 = lval1 (10,0):=by decide +kernel
private theorem lc1_10_1: lb (10,1) 1 = lval1 (10,1):=by decide +kernel
private theorem lc1_10_2: lb (10,2) 1 = lval1 (10,2):=by decide +kernel
private theorem lc1_10_3: lb (10,3) 1 = lval1 (10,3):=by decide +kernel
private theorem lc1_10_4: lb (10,4) 1 = lval1 (10,4):=by decide +kernel
private theorem lc1_10_5: lb (10,5) 1 = lval1 (10,5):=by decide +kernel
private theorem lc1_10_6: lb (10,6) 1 = lval1 (10,6):=by decide +kernel
private theorem lc1_10_7: lb (10,7) 1 = lval1 (10,7):=by decide +kernel
private theorem lc1_10_8: lb (10,8) 1 = lval1 (10,8):=by decide +kernel
private theorem lc1_10_9: lb (10,9) 1 = lval1 (10,9):=by decide +kernel
private theorem lc1_10_10: lb (10,10) 1 = lval1 (10,10):=by decide +kernel
private theorem lrow1_10 (k:Fin 11) : lb (10,k.val) 1 = lval1 (10,k.val):=by
  fin_cases k
  · exact lc1_10_0
  · exact lc1_10_1
  · exact lc1_10_2
  · exact lc1_10_3
  · exact lc1_10_4
  · exact lc1_10_5
  · exact lc1_10_6
  · exact lc1_10_7
  · exact lc1_10_8
  · exact lc1_10_9
  · exact lc1_10_10
private theorem lc1_11_0: lb (11,0) 1 = lval1 (11,0):=by decide +kernel
private theorem lc1_11_1: lb (11,1) 1 = lval1 (11,1):=by decide +kernel
private theorem lc1_11_2: lb (11,2) 1 = lval1 (11,2):=by decide +kernel
private theorem lc1_11_3: lb (11,3) 1 = lval1 (11,3):=by decide +kernel
private theorem lc1_11_4: lb (11,4) 1 = lval1 (11,4):=by decide +kernel
private theorem lc1_11_5: lb (11,5) 1 = lval1 (11,5):=by decide +kernel
private theorem lc1_11_6: lb (11,6) 1 = lval1 (11,6):=by decide +kernel
private theorem lc1_11_7: lb (11,7) 1 = lval1 (11,7):=by decide +kernel
private theorem lc1_11_8: lb (11,8) 1 = lval1 (11,8):=by decide +kernel
private theorem lc1_11_9: lb (11,9) 1 = lval1 (11,9):=by decide +kernel
private theorem lc1_11_10: lb (11,10) 1 = lval1 (11,10):=by decide +kernel
private theorem lc1_11_11: lb (11,11) 1 = lval1 (11,11):=by decide +kernel
private theorem lrow1_11 (k:Fin 12) : lb (11,k.val) 1 = lval1 (11,k.val):=by
  fin_cases k
  · exact lc1_11_0
  · exact lc1_11_1
  · exact lc1_11_2
  · exact lc1_11_3
  · exact lc1_11_4
  · exact lc1_11_5
  · exact lc1_11_6
  · exact lc1_11_7
  · exact lc1_11_8
  · exact lc1_11_9
  · exact lc1_11_10
  · exact lc1_11_11
private theorem lc1_12_0: lb (12,0) 1 = lval1 (12,0):=by decide +kernel
private theorem lc1_12_1: lb (12,1) 1 = lval1 (12,1):=by decide +kernel
private theorem lc1_12_2: lb (12,2) 1 = lval1 (12,2):=by decide +kernel
private theorem lc1_12_3: lb (12,3) 1 = lval1 (12,3):=by decide +kernel
private theorem lc1_12_4: lb (12,4) 1 = lval1 (12,4):=by decide +kernel
private theorem lc1_12_5: lb (12,5) 1 = lval1 (12,5):=by decide +kernel
private theorem lc1_12_6: lb (12,6) 1 = lval1 (12,6):=by decide +kernel
private theorem lc1_12_7: lb (12,7) 1 = lval1 (12,7):=by decide +kernel
private theorem lc1_12_8: lb (12,8) 1 = lval1 (12,8):=by decide +kernel
private theorem lc1_12_9: lb (12,9) 1 = lval1 (12,9):=by decide +kernel
private theorem lc1_12_10: lb (12,10) 1 = lval1 (12,10):=by decide +kernel
private theorem lc1_12_11: lb (12,11) 1 = lval1 (12,11):=by decide +kernel
private theorem lc1_12_12: lb (12,12) 1 = lval1 (12,12):=by decide +kernel
private theorem lrow1_12 (k:Fin 13) : lb (12,k.val) 1 = lval1 (12,k.val):=by
  fin_cases k
  · exact lc1_12_0
  · exact lc1_12_1
  · exact lc1_12_2
  · exact lc1_12_3
  · exact lc1_12_4
  · exact lc1_12_5
  · exact lc1_12_6
  · exact lc1_12_7
  · exact lc1_12_8
  · exact lc1_12_9
  · exact lc1_12_10
  · exact lc1_12_11
  · exact lc1_12_12
private theorem lcert1 (n k:ℕ) (lo:2≤n) (up:n≤12) (hk:k≤n):lb (n,k) 1=lval1 (n,k):=by
  interval_cases n
  · exact lrow1_2 ⟨k,by omega⟩
  · exact lrow1_3 ⟨k,by omega⟩
  · exact lrow1_4 ⟨k,by omega⟩
  · exact lrow1_5 ⟨k,by omega⟩
  · exact lrow1_6 ⟨k,by omega⟩
  · exact lrow1_7 ⟨k,by omega⟩
  · exact lrow1_8 ⟨k,by omega⟩
  · exact lrow1_9 ⟨k,by omega⟩
  · exact lrow1_10 ⟨k,by omega⟩
  · exact lrow1_11 ⟨k,by omega⟩
  · exact lrow1_12 ⟨k,by omega⟩
private def Lt (v:Mode) (h:ℕ):ShotIntBox:=if h=0 then lval0 v else lval1 v
private theorem mx {j k:Mode} (jv:valid 6 j) (kv:valid 6 k) : mixed yb tb mb lb j k = mixed yb tb mb Lt j k := by
  obtain ⟨jl,ju,jk⟩:=jv;obtain ⟨kl,ku,kk⟩:=kv
  have e0: lb (plusIdx j k) 0=lval0 (plusIdx j k):=lcert0 _ _ (by omega) (by omega) (by omega)
  have e1: lb (plusIdx j k) 1=lval1 (plusIdx j k):=lcert1 _ _ (by omega) (by omega) (by omega)
  simp only [mixed,Lt,e0,e1,ite_true,one_ne_zero,ite_false]
private theorem total_congr (l:List Mode) (f g:Mode→ShotIntBox) (e:∀ i∈l,f i=g i):total l f=total l g:=by
  unfold total;rw [List.map_congr_left e]
private def rowValcR1 : ℕ→ShotIntBox
  | 0=>⟨⟨387292250052977097600467,136602543407079⟩,⟨-300077942047166041603106,136602543407079⟩⟩
  | 1=>⟨⟨387292250052977097600468,136602543407084⟩,⟨300077942047166041603108,136602543407085⟩⟩
  | _=>whole 0
private def rowValcR2 : ℕ→ShotIntBox
  | 0=>⟨⟨-4129812472465395761108,3116914898023⟩,⟨1148230783866418076045,3116914898023⟩⟩
  | 1=>⟨⟨-120021029127180040125452,63888721438415⟩,⟨1,63888721438415⟩⟩
  | 2=>⟨⟨-4129812472465395761108,3116914898024⟩,⟨-1148230783866418076043,3116914898023⟩⟩
  | _=>whole 0
private def rowValcR3 : ℕ→ShotIntBox
  | 0=>⟨⟨35654711030327775138,48194907840⟩,⟨4184266362197830412,48194907840⟩⟩
  | 1=>⟨⟨3008132969779624872982,4661115887445⟩,⟨-1015990081961850519815,4661115887444⟩⟩
  | 2=>⟨⟨3008132969779624872983,4752465200337⟩,⟨1015990081961850519818,4752465200337⟩⟩
  | 3=>⟨⟨35654711030327775138,48194907841⟩,⟨-4184266362197830410,48194907841⟩⟩
  | _=>whole 0
private def rowValcR4 : ℕ→ShotIntBox
  | 0=>⟨⟨-265084698823124933,641166599⟩,⟨-146482288924795508,641166598⟩⟩
  | 1=>⟨⟨-36543098899446144639,69267283199⟩,⟨7256378343830350250,69267283199⟩⟩
  | 2=>⟨⟨-257232989870489278201,387274951459⟩,⟨1,387274951458⟩⟩
  | 3=>⟨⟨-36543098899446144639,87372509970⟩,⟨-7256378343830350248,87372509970⟩⟩
  | 4=>⟨⟨-265084698823124933,641166599⟩,⟨146482288924795510,641166600⟩⟩
  | _=>whole 0
private def rowValcR5 : ℕ→ShotIntBox
  | 0=>⟨⟨1601182164976297,7772470⟩,⟨1988309829810857,7772469⟩⟩
  | 1=>⟨⟨434259252456695838,894455777⟩,⟨50379268800640463,894455777⟩⟩
  | 2=>⟨⟨9987204355124094455,30343784516⟩,⟨-173246433482069304,30343784516⟩⟩
  | 3=>⟨⟨9987204355124094455,34562452138⟩,⟨173246433482069307,34562452138⟩⟩
  | 4=>⟨⟨434259252456695838,1362323673⟩,⟨-50379268800640461,1362323674⟩⟩
  | 5=>⟨⟨1601182164976297,7772470⟩,⟨-1988309829810855,7772470⟩⟩
  | _=>whole 0
private def rowValcR6 : ℕ→ShotIntBox
  | 0=>⟨⟨-6152257062971,93195⟩,⟨-20619834255419,93195⟩⟩
  | 1=>⟨⟨-4199945923370837,14250957⟩,⟨-2035242938505909,14250957⟩⟩
  | 2=>⟨⟨-198475563632636786,755186247⟩,⟨3342003800481296,755186247⟩⟩
  | 3=>⟨⟨-746674866046061246,1928544262⟩,⟨1,1928544262⟩⟩
  | 4=>⟨⟨-198475563632636786,910343174⟩,⟨-3342003800481294,910343174⟩⟩
  | 5=>⟨⟨-4199945923370837,20999978⟩,⟨2035242938505911,20999978⟩⟩
  | 6=>⟨⟨-6152257062971,93195⟩,⟨20619834255421,93195⟩⟩
  | _=>whole 0
private def rowValc : Mode→ShotIntBox
  | (1,k)=>rowValcR1 k
  | (2,k)=>rowValcR2 k
  | (3,k)=>rowValcR3 k
  | (4,k)=>rowValcR4 k
  | (5,k)=>rowValcR5 k
  | (6,k)=>rowValcR6 k
  | _=>whole 0
private def calcc (i:Mode):ShotIntBox:=tb i
private theorem rcc_1_0: calcc (1,0)=rowValc (1,0):=by decide +kernel
private theorem rcc_1_1: calcc (1,1)=rowValc (1,1):=by decide +kernel
private theorem rwc_1 (k:Fin 2):calcc (1,k.val)=rowValc (1,k.val):=by
  fin_cases k
  · exact rcc_1_0
  · exact rcc_1_1
private theorem rcc_2_0: calcc (2,0)=rowValc (2,0):=by decide +kernel
private theorem rcc_2_1: calcc (2,1)=rowValc (2,1):=by decide +kernel
private theorem rcc_2_2: calcc (2,2)=rowValc (2,2):=by decide +kernel
private theorem rwc_2 (k:Fin 3):calcc (2,k.val)=rowValc (2,k.val):=by
  fin_cases k
  · exact rcc_2_0
  · exact rcc_2_1
  · exact rcc_2_2
private theorem rcc_3_0: calcc (3,0)=rowValc (3,0):=by decide +kernel
private theorem rcc_3_1: calcc (3,1)=rowValc (3,1):=by decide +kernel
private theorem rcc_3_2: calcc (3,2)=rowValc (3,2):=by decide +kernel
private theorem rcc_3_3: calcc (3,3)=rowValc (3,3):=by decide +kernel
private theorem rwc_3 (k:Fin 4):calcc (3,k.val)=rowValc (3,k.val):=by
  fin_cases k
  · exact rcc_3_0
  · exact rcc_3_1
  · exact rcc_3_2
  · exact rcc_3_3
private theorem rcc_4_0: calcc (4,0)=rowValc (4,0):=by decide +kernel
private theorem rcc_4_1: calcc (4,1)=rowValc (4,1):=by decide +kernel
private theorem rcc_4_2: calcc (4,2)=rowValc (4,2):=by decide +kernel
private theorem rcc_4_3: calcc (4,3)=rowValc (4,3):=by decide +kernel
private theorem rcc_4_4: calcc (4,4)=rowValc (4,4):=by decide +kernel
private theorem rwc_4 (k:Fin 5):calcc (4,k.val)=rowValc (4,k.val):=by
  fin_cases k
  · exact rcc_4_0
  · exact rcc_4_1
  · exact rcc_4_2
  · exact rcc_4_3
  · exact rcc_4_4
private theorem rcc_5_0: calcc (5,0)=rowValc (5,0):=by decide +kernel
private theorem rcc_5_1: calcc (5,1)=rowValc (5,1):=by decide +kernel
private theorem rcc_5_2: calcc (5,2)=rowValc (5,2):=by decide +kernel
private theorem rcc_5_3: calcc (5,3)=rowValc (5,3):=by decide +kernel
private theorem rcc_5_4: calcc (5,4)=rowValc (5,4):=by decide +kernel
private theorem rcc_5_5: calcc (5,5)=rowValc (5,5):=by decide +kernel
private theorem rwc_5 (k:Fin 6):calcc (5,k.val)=rowValc (5,k.val):=by
  fin_cases k
  · exact rcc_5_0
  · exact rcc_5_1
  · exact rcc_5_2
  · exact rcc_5_3
  · exact rcc_5_4
  · exact rcc_5_5
private theorem rcc_6_0: calcc (6,0)=rowValc (6,0):=by decide +kernel
private theorem rcc_6_1: calcc (6,1)=rowValc (6,1):=by decide +kernel
private theorem rcc_6_2: calcc (6,2)=rowValc (6,2):=by decide +kernel
private theorem rcc_6_3: calcc (6,3)=rowValc (6,3):=by decide +kernel
private theorem rcc_6_4: calcc (6,4)=rowValc (6,4):=by decide +kernel
private theorem rcc_6_5: calcc (6,5)=rowValc (6,5):=by decide +kernel
private theorem rcc_6_6: calcc (6,6)=rowValc (6,6):=by decide +kernel
private theorem rwc_6 (k:Fin 7):calcc (6,k.val)=rowValc (6,k.val):=by
  fin_cases k
  · exact rcc_6_0
  · exact rcc_6_1
  · exact rcc_6_2
  · exact rcc_6_3
  · exact rcc_6_4
  · exact rcc_6_5
  · exact rcc_6_6
private theorem eqc : total modes calcc=total modes rowValc:=by
  apply total_congr; rintro ⟨n,k⟩ h;obtain ⟨lo,up,ki⟩:=mode_valid h
  change 0<n at lo;change n≤6 at up;change k≤n at ki;interval_cases n
  · exact rwc_1 ⟨k,by omega⟩
  · exact rwc_2 ⟨k,by omega⟩
  · exact rwc_3 ⟨k,by omega⟩
  · exact rwc_4 ⟨k,by omega⟩
  · exact rwc_5 ⟨k,by omega⟩
  · exact rwc_6 ⟨k,by omega⟩
theorem box_cb6 : cb6 = ⟨⟨652080266129786060362909,353453614101966⟩,⟨29,353453614101964⟩⟩ := by
  change total modes calcc=_;rw [eqc];decide +kernel
private def rowValrR1 : ℕ→ShotIntBox
  | 0=>⟨⟨611896077478952050042944,650012152000885⟩,⟨-43662532009452648008099,650012152000881⟩⟩
  | 1=>⟨⟨611896077478952050042944,649986292684582⟩,⟨43662532009452648008005,649986292684574⟩⟩
  | _=>whole 0
private def rowValrR2 : ℕ→ShotIntBox
  | 0=>⟨⟨-1787548919385205899360,6793778245515⟩,⟨-1799076437162513926040,6793778245516⟩⟩
  | 1=>⟨⟨-100309114460517703110568,171110240338990⟩,⟨-52,171110240338991⟩⟩
  | 2=>⟨⟨-1787548919385205899362,6793676941760⟩,⟨1799076437162513925928,6793676941759⟩⟩
  | _=>whole 0
private def rowValrR3 : ℕ→ShotIntBox
  | 0=>⟨⟨4413547016922913198,61579574467⟩,⟨12029242407629789783,61579574465⟩⟩
  | 1=>⟨⟨1890945517318352968632,7016354908544⟩,⟨240978026571452263794,7016354908542⟩⟩
  | 2=>⟨⟨1890945517318352968631,7132866609537⟩,⟨-240978026571452263895,7132866609532⟩⟩
  | 3=>⟨⟨4413547016922913202,61578595599⟩,⟨-12029242407629789887,61578595601⟩⟩
  | _=>whole 0
private def rowValrR4 : ℕ→ShotIntBox
  | 0=>⟨⟨2408938201507073,557436683⟩,⟨-78058251345783140,557436689⟩⟩
  | 1=>⟨⟨-13029833964267876204,90562633590⟩,⟨-7464555568871064804,90562633586⟩⟩
  | 2=>⟨⟨-128849009559467741316,538774036538⟩,⟨-52,538774036541⟩⟩
  | 3=>⟨⟨-13029833964267876207,111989401316⟩,⟨7464555568871064695,111989401313⟩⟩
  | 4=>⟨⟨2408938201507072,557429502⟩,⟨78058251345783029,557429503⟩⟩
  | _=>whole 0
private def rowValrR5 : ℕ→ShotIntBox
  | 0=>⟨⟨-206951756785953,5255240⟩,⟨474843762963092,5255243⟩⟩
  | 1=>⟨⟨73761788355141981,931171686⟩,⟨102716801321078885,931171681⟩⟩
  | 2=>⟨⟨3713501930794434598,28396545949⟩,⟨1178252282315523997,28396545948⟩⟩
  | 3=>⟨⟨3713501930794434600,32040018170⟩,⟨-1178252282315524099,32040018166⟩⟩
  | 4=>⟨⟨73761788355141983,1371811170⟩,⟨-102716801321078989,1371811169⟩⟩
  | 5=>⟨⟨-206951756785950,5255210⟩,⟨-474843762963202,5255212⟩⟩
  | _=>whole 0
private def rowValrR6 : ℕ→ShotIntBox
  | 0=>⟨⟨2568863310705,51965⟩,⟨-2531285195038,51968⟩⟩
  | 1=>⟨⟨-238277111480020,11027437⟩,⟨-1015930100957069,11027441⟩⟩
  | 2=>⟨⟨-51681505294368686,648976147⟩,⟨-29283938712864578,648976151⟩⟩
  | 3=>⟨⟨-254896096785657367,1765663304⟩,⟨-52,1765663301⟩⟩
  | 4=>⟨⟨-51681505294368688,774869354⟩,⟨29283938712864469,774869351⟩⟩
  | 5=>⟨⟨-238277111480022,15912392⟩,⟨1015930100956959,15912391⟩⟩
  | 6=>⟨⟨2568863310702,51966⟩,⟨2531285194935,51966⟩⟩
  | _=>whole 0
private def rowValr : Mode→ShotIntBox
  | (1,k)=>rowValrR1 k
  | (2,k)=>rowValrR2 k
  | (3,k)=>rowValrR3 k
  | (4,k)=>rowValrR4 k
  | (5,k)=>rowValrR5 k
  | (6,k)=>rowValrR6 k
  | _=>whole 0
private def calcr (i:Mode):ShotIntBox:=total modes (pair yb tb mb i)
private theorem rcr_1_0: calcr (1,0)=rowValr (1,0):=by decide +kernel
private theorem rcr_1_1: calcr (1,1)=rowValr (1,1):=by decide +kernel
private theorem rwr_1 (k:Fin 2):calcr (1,k.val)=rowValr (1,k.val):=by
  fin_cases k
  · exact rcr_1_0
  · exact rcr_1_1
private theorem rcr_2_0: calcr (2,0)=rowValr (2,0):=by decide +kernel
private theorem rcr_2_1: calcr (2,1)=rowValr (2,1):=by decide +kernel
private theorem rcr_2_2: calcr (2,2)=rowValr (2,2):=by decide +kernel
private theorem rwr_2 (k:Fin 3):calcr (2,k.val)=rowValr (2,k.val):=by
  fin_cases k
  · exact rcr_2_0
  · exact rcr_2_1
  · exact rcr_2_2
private theorem rcr_3_0: calcr (3,0)=rowValr (3,0):=by decide +kernel
private theorem rcr_3_1: calcr (3,1)=rowValr (3,1):=by decide +kernel
private theorem rcr_3_2: calcr (3,2)=rowValr (3,2):=by decide +kernel
private theorem rcr_3_3: calcr (3,3)=rowValr (3,3):=by decide +kernel
private theorem rwr_3 (k:Fin 4):calcr (3,k.val)=rowValr (3,k.val):=by
  fin_cases k
  · exact rcr_3_0
  · exact rcr_3_1
  · exact rcr_3_2
  · exact rcr_3_3
private theorem rcr_4_0: calcr (4,0)=rowValr (4,0):=by decide +kernel
private theorem rcr_4_1: calcr (4,1)=rowValr (4,1):=by decide +kernel
private theorem rcr_4_2: calcr (4,2)=rowValr (4,2):=by decide +kernel
private theorem rcr_4_3: calcr (4,3)=rowValr (4,3):=by decide +kernel
private theorem rcr_4_4: calcr (4,4)=rowValr (4,4):=by decide +kernel
private theorem rwr_4 (k:Fin 5):calcr (4,k.val)=rowValr (4,k.val):=by
  fin_cases k
  · exact rcr_4_0
  · exact rcr_4_1
  · exact rcr_4_2
  · exact rcr_4_3
  · exact rcr_4_4
private theorem rcr_5_0: calcr (5,0)=rowValr (5,0):=by decide +kernel
private theorem rcr_5_1: calcr (5,1)=rowValr (5,1):=by decide +kernel
private theorem rcr_5_2: calcr (5,2)=rowValr (5,2):=by decide +kernel
private theorem rcr_5_3: calcr (5,3)=rowValr (5,3):=by decide +kernel
private theorem rcr_5_4: calcr (5,4)=rowValr (5,4):=by decide +kernel
private theorem rcr_5_5: calcr (5,5)=rowValr (5,5):=by decide +kernel
private theorem rwr_5 (k:Fin 6):calcr (5,k.val)=rowValr (5,k.val):=by
  fin_cases k
  · exact rcr_5_0
  · exact rcr_5_1
  · exact rcr_5_2
  · exact rcr_5_3
  · exact rcr_5_4
  · exact rcr_5_5
private theorem rcr_6_0: calcr (6,0)=rowValr (6,0):=by decide +kernel
private theorem rcr_6_1: calcr (6,1)=rowValr (6,1):=by decide +kernel
private theorem rcr_6_2: calcr (6,2)=rowValr (6,2):=by decide +kernel
private theorem rcr_6_3: calcr (6,3)=rowValr (6,3):=by decide +kernel
private theorem rcr_6_4: calcr (6,4)=rowValr (6,4):=by decide +kernel
private theorem rcr_6_5: calcr (6,5)=rowValr (6,5):=by decide +kernel
private theorem rcr_6_6: calcr (6,6)=rowValr (6,6):=by decide +kernel
private theorem rwr_6 (k:Fin 7):calcr (6,k.val)=rowValr (6,k.val):=by
  fin_cases k
  · exact rcr_6_0
  · exact rcr_6_1
  · exact rcr_6_2
  · exact rcr_6_3
  · exact rcr_6_4
  · exact rcr_6_5
  · exact rcr_6_6
private theorem eqr : total modes calcr=total modes rowValr:=by
  apply total_congr; rintro ⟨n,k⟩ h;obtain ⟨lo,up,ki⟩:=mode_valid h
  change 0<n at lo;change n≤6 at up;change k≤n at ki;interval_cases n
  · exact rwr_1 ⟨k,by omega⟩
  · exact rwr_2 ⟨k,by omega⟩
  · exact rwr_3 ⟨k,by omega⟩
  · exact rwr_4 ⟨k,by omega⟩
  · exact rwr_5 ⟨k,by omega⟩
  · exact rwr_6 ⟨k,by omega⟩
theorem box_rb6 : rb6 = ⟨⟨1123550972310685851308562,1499776927447498⟩,⟨-1425,1499776927447481⟩⟩ := by
  change total modes calcr=_;rw [eqr];decide +kernel
private def rowValkR1 : ℕ→ShotIntBox
  | 0=>⟨⟨520236940365052075277833,580519590617589⟩,⟨56680975210411108802443,580519590617587⟩⟩
  | 1=>⟨⟨520236940365052075277827,580507396046108⟩,⟨-56680975210411108802515,580507396046106⟩⟩
  | _=>whole 0
private def rowValkR2 : ℕ→ShotIntBox
  | 0=>⟨⟨-55524866002260612714,4538687904211⟩,⟨-1418949009725361070502,4538687904211⟩⟩
  | 1=>⟨⟨-54698101055504648976234,130605005121121⟩,⟨-38,130605005121123⟩⟩
  | 2=>⟨⟨-55524866002260612727,4538622125010⟩,⟨1418949009725361070425,4538622125007⟩⟩
  | _=>whole 0
private def rowValkR3 : ℕ→ShotIntBox
  | 0=>⟨⟨-2579375626917512054,28182482067⟩,⟨3994773753449289674,28182482066⟩⟩
  | 1=>⟨⟨850535839745065447647,3583289131780⟩,⟨376328117670371731699,3583289131779⟩⟩
  | 2=>⟨⟨850535839745065447645,3642933127987⟩,⟨-376328117670371731776,3642933127987⟩⟩
  | 3=>⟨⟨-2579375626917512065,28181945810⟩,⟨-3994773753449289748,28181945811⟩⟩
  | _=>whole 0
private def rowValkR4 : ℕ→ShotIntBox
  | 0=>⟨⟨18149170313402688,190658360⟩,⟨-11038204939347881,190658359⟩⟩
  | 1=>⟨⟨-2659338592396693170,39968721109⟩,⟨-5019504365430629488,39968721110⟩⟩
  | 2=>⟨⟨-53252004504895466834,253253108025⟩,⟨-39,253253108025⟩⟩
  | 3=>⟨⟨-2659338592396693176,49453747544⟩,⟨5019504365430629418,49453747542⟩⟩
  | 4=>⟨⟨18149170313402678,190655254⟩,⟨11038204939347812,190655254⟩⟩
  | _=>whole 0
private def rowValkR5 : ℕ→ShotIntBox
  | 0=>⟨⟨-109730075233444,1433242⟩,⟨14983078371286,1433241⟩⟩
  | 1=>⟨⟨-3656008189811939,331942146⟩,⟨36409205596948077,331942144⟩⟩
  | 2=>⟨⟨1152159873345377981,10277730716⟩,⟨722077977284799515,10277730716⟩⟩
  | 3=>⟨⟨1152159873345377978,11597981715⟩,⟨-722077977284799585,11597981715⟩⟩
  | 4=>⟨⟨-3656008189811948,489281612⟩,⟨-36409205596948144,489281612⟩⟩
  | 5=>⟨⟨-109730075233453,1433231⟩,⟨-14983078371353,1433229⟩⟩
  | _=>whole 0
private def rowValkR6 : ℕ→ShotIntBox
  | 0=>⟨⟨613010813867,11866⟩,⟨164025478863,11865⟩⟩
  | 1=>⟨⟨131770814478785,3203696⟩,⟨-199498479634164,3203696⟩⟩
  | 2=>⟨⟨-9650667573022331,211674808⟩,⟨-13992617886557017,211674807⟩⟩
  | 3=>⟨⟨-78901909712387478,582122963⟩,⟨-35,582122960⟩⟩
  | 4=>⟨⟨-9650667573022338,252772698⟩,⟨13992617886556947,252772697⟩⟩
  | 5=>⟨⟨131770814478775,4623707⟩,⟨199498479634101,4623706⟩⟩
  | 6=>⟨⟨613010813859,11865⟩,⟨-164025478927,11865⟩⟩
  | _=>whole 0
private def rowValk : Mode→ShotIntBox
  | (1,k)=>rowValkR1 k
  | (2,k)=>rowValkR2 k
  | (3,k)=>rowValkR3 k
  | (4,k)=>rowValkR4 k
  | (5,k)=>rowValkR5 k
  | (6,k)=>rowValkR6 k
  | _=>whole 0
private def calck (i:Mode):ShotIntBox:=total modes (fun j=>pair yb tb mb i j*mb (plusIdx i j) 0)
private theorem rck_1_0: calck (1,0)=rowValk (1,0):=by decide +kernel
private theorem rck_1_1: calck (1,1)=rowValk (1,1):=by decide +kernel
private theorem rwk_1 (k:Fin 2):calck (1,k.val)=rowValk (1,k.val):=by
  fin_cases k
  · exact rck_1_0
  · exact rck_1_1
private theorem rck_2_0: calck (2,0)=rowValk (2,0):=by decide +kernel
private theorem rck_2_1: calck (2,1)=rowValk (2,1):=by decide +kernel
private theorem rck_2_2: calck (2,2)=rowValk (2,2):=by decide +kernel
private theorem rwk_2 (k:Fin 3):calck (2,k.val)=rowValk (2,k.val):=by
  fin_cases k
  · exact rck_2_0
  · exact rck_2_1
  · exact rck_2_2
private theorem rck_3_0: calck (3,0)=rowValk (3,0):=by decide +kernel
private theorem rck_3_1: calck (3,1)=rowValk (3,1):=by decide +kernel
private theorem rck_3_2: calck (3,2)=rowValk (3,2):=by decide +kernel
private theorem rck_3_3: calck (3,3)=rowValk (3,3):=by decide +kernel
private theorem rwk_3 (k:Fin 4):calck (3,k.val)=rowValk (3,k.val):=by
  fin_cases k
  · exact rck_3_0
  · exact rck_3_1
  · exact rck_3_2
  · exact rck_3_3
private theorem rck_4_0: calck (4,0)=rowValk (4,0):=by decide +kernel
private theorem rck_4_1: calck (4,1)=rowValk (4,1):=by decide +kernel
private theorem rck_4_2: calck (4,2)=rowValk (4,2):=by decide +kernel
private theorem rck_4_3: calck (4,3)=rowValk (4,3):=by decide +kernel
private theorem rck_4_4: calck (4,4)=rowValk (4,4):=by decide +kernel
private theorem rwk_4 (k:Fin 5):calck (4,k.val)=rowValk (4,k.val):=by
  fin_cases k
  · exact rck_4_0
  · exact rck_4_1
  · exact rck_4_2
  · exact rck_4_3
  · exact rck_4_4
private theorem rck_5_0: calck (5,0)=rowValk (5,0):=by decide +kernel
private theorem rck_5_1: calck (5,1)=rowValk (5,1):=by decide +kernel
private theorem rck_5_2: calck (5,2)=rowValk (5,2):=by decide +kernel
private theorem rck_5_3: calck (5,3)=rowValk (5,3):=by decide +kernel
private theorem rck_5_4: calck (5,4)=rowValk (5,4):=by decide +kernel
private theorem rck_5_5: calck (5,5)=rowValk (5,5):=by decide +kernel
private theorem rwk_5 (k:Fin 6):calck (5,k.val)=rowValk (5,k.val):=by
  fin_cases k
  · exact rck_5_0
  · exact rck_5_1
  · exact rck_5_2
  · exact rck_5_3
  · exact rck_5_4
  · exact rck_5_5
private theorem rck_6_0: calck (6,0)=rowValk (6,0):=by decide +kernel
private theorem rck_6_1: calck (6,1)=rowValk (6,1):=by decide +kernel
private theorem rck_6_2: calck (6,2)=rowValk (6,2):=by decide +kernel
private theorem rck_6_3: calck (6,3)=rowValk (6,3):=by decide +kernel
private theorem rck_6_4: calck (6,4)=rowValk (6,4):=by decide +kernel
private theorem rck_6_5: calck (6,5)=rowValk (6,5):=by decide +kernel
private theorem rck_6_6: calck (6,6)=rowValk (6,6):=by decide +kernel
private theorem rwk_6 (k:Fin 7):calck (6,k.val)=rowValk (6,k.val):=by
  fin_cases k
  · exact rck_6_0
  · exact rck_6_1
  · exact rck_6_2
  · exact rck_6_3
  · exact rck_6_4
  · exact rck_6_5
  · exact rck_6_6
private theorem eqk : total modes calck=total modes rowValk:=by
  apply total_congr; rintro ⟨n,k⟩ h;obtain ⟨lo,up,ki⟩:=mode_valid h
  change 0<n at lo;change n≤6 at up;change k≤n at ki;interval_cases n
  · exact rwk_1 ⟨k,by omega⟩
  · exact rwk_2 ⟨k,by omega⟩
  · exact rwk_3 ⟨k,by omega⟩
  · exact rwk_4 ⟨k,by omega⟩
  · exact rwk_5 ⟨k,by omega⟩
  · exact rwk_6 ⟨k,by omega⟩
theorem box_kb6 : kb6 = ⟨⟨1974608614674550333991316,2616717399232484⟩,⟨-1904,2616717399232444⟩⟩ := by
  change (whole 2).mul (total modes calck)=_;rw [eqk];decide +kernel
private def rowValhR1 : ℕ→ShotIntBox
  | 0=>⟨⟨384059537263476515416058,914374173906468⟩,⟨10839289497885064275796,914374173906471⟩⟩
  | 1=>⟨⟨384059537263476515416083,914353908689110⟩,⟨-10839289497885064275976,914353908689112⟩⟩
  | _=>whole 0
private def rowValhR2 : ℕ→ShotIntBox
  | 0=>⟨⟨-207370002604447305174,4103126457381⟩,⟨-1287975319518548496648,4103126457384⟩⟩
  | 1=>⟨⟨-45810759052340576826995,122734852997936⟩,⟨-47,122734852997935⟩⟩
  | 2=>⟨⟨-207370002604447305175,4103005267107⟩,⟨1287975319518548496540,4103005267107⟩⟩
  | _=>whole 0
private def rowValhR3 : ℕ→ShotIntBox
  | 0=>⟨⟨-2348610325706504874,21698000761⟩,⟨3866415495691938401,21698000758⟩⟩
  | 1=>⟨⟨744782132456225666768,3527729324433⟩,⟨292416670781040448065,3527729324431⟩⟩
  | 2=>⟨⟨744782132456225666767,3568568604993⟩,⟨-292416670781040448174,3568568604991⟩⟩
  | 3=>⟨⟨-2348610325706504876,21697069089⟩,⟨-3866415495691938510,21697069089⟩⟩
  | _=>whole 0
private def rowValhR4 : ℕ→ShotIntBox
  | 0=>⟨⟨17024580495550228,137057471⟩,⟨-10120637562110752,137057473⟩⟩
  | 1=>⟨⟨-2576062860190097540,31120888416⟩,⟨-4449977280281310824,31120888417⟩⟩
  | 2=>⟨⟨-46220560625579117848,205846612358⟩,⟨-48,205846612357⟩⟩
  | 3=>⟨⟨-2576062860190097541,36795600925⟩,⟨4449977280281310716,36795600921⟩⟩
  | 4=>⟨⟨17024580495550228,137051960⟩,⟨10120637562110643,137051963⟩⟩
  | _=>whole 0
private def rowValhR5 : ℕ→ShotIntBox
  | 0=>⟨⟨-100779062032505,954828⟩,⟨11610909759915,954824⟩⟩
  | 1=>⟨⟨-3006508682535010,251428328⟩,⟨33463081666273564,251428334⟩⟩
  | 2=>⟨⟨1031105751739964214,8555393638⟩,⟨622882827636466636,8555393639⟩⟩
  | 3=>⟨⟨1031105751739964214,9465464242⟩,⟨-622882827636466747,9465464241⟩⟩
  | 4=>⟨⟨-3006508682535012,345336227⟩,⟨-33463081666273673,345336227⟩⟩
  | 5=>⟨⟨-100779062032507,954800⟩,⟨-11610909760023,954802⟩⟩
  | _=>whole 0
private def rowValhR6 : ℕ→ShotIntBox
  | 0=>⟨⟨551389325771,7607⟩,⟨161537089809,7606⟩⟩
  | 1=>⟨⟨121665764128670,2221888⟩,⟨-181552118411770,2221889⟩⟩
  | 2=>⟨⟨-8853769512619022,149795629⟩,⟨-12504197165445049,149795629⟩⟩
  | 3=>⟨⟨-69962985672535559,470590744⟩,⟨-49,470590735⟩⟩
  | 4=>⟨⟨-8853769512619022,174790422⟩,⟨12504197165444940,174790428⟩⟩
  | 5=>⟨⟨121665764128669,3030370⟩,⟨181552118411661,3030369⟩⟩
  | 6=>⟨⟨551389325770,7607⟩,⟨-161537089917,7606⟩⟩
  | _=>whole 0
private def rowValh : Mode→ShotIntBox
  | (1,k)=>rowValhR1 k
  | (2,k)=>rowValhR2 k
  | (3,k)=>rowValhR3 k
  | (4,k)=>rowValhR4 k
  | (5,k)=>rowValhR5 k
  | (6,k)=>rowValhR6 k
  | _=>whole 0
private def calch (i:Mode):ShotIntBox:=total modes (mixed yb tb mb Lt i)
private theorem rch_1_0: calch (1,0)=rowValh (1,0):=by decide +kernel
private theorem rch_1_1: calch (1,1)=rowValh (1,1):=by decide +kernel
private theorem rwh_1 (k:Fin 2):calch (1,k.val)=rowValh (1,k.val):=by
  fin_cases k
  · exact rch_1_0
  · exact rch_1_1
private theorem rch_2_0: calch (2,0)=rowValh (2,0):=by decide +kernel
private theorem rch_2_1: calch (2,1)=rowValh (2,1):=by decide +kernel
private theorem rch_2_2: calch (2,2)=rowValh (2,2):=by decide +kernel
private theorem rwh_2 (k:Fin 3):calch (2,k.val)=rowValh (2,k.val):=by
  fin_cases k
  · exact rch_2_0
  · exact rch_2_1
  · exact rch_2_2
private theorem rch_3_0: calch (3,0)=rowValh (3,0):=by decide +kernel
private theorem rch_3_1: calch (3,1)=rowValh (3,1):=by decide +kernel
private theorem rch_3_2: calch (3,2)=rowValh (3,2):=by decide +kernel
private theorem rch_3_3: calch (3,3)=rowValh (3,3):=by decide +kernel
private theorem rwh_3 (k:Fin 4):calch (3,k.val)=rowValh (3,k.val):=by
  fin_cases k
  · exact rch_3_0
  · exact rch_3_1
  · exact rch_3_2
  · exact rch_3_3
private theorem rch_4_0: calch (4,0)=rowValh (4,0):=by decide +kernel
private theorem rch_4_1: calch (4,1)=rowValh (4,1):=by decide +kernel
private theorem rch_4_2: calch (4,2)=rowValh (4,2):=by decide +kernel
private theorem rch_4_3: calch (4,3)=rowValh (4,3):=by decide +kernel
private theorem rch_4_4: calch (4,4)=rowValh (4,4):=by decide +kernel
private theorem rwh_4 (k:Fin 5):calch (4,k.val)=rowValh (4,k.val):=by
  fin_cases k
  · exact rch_4_0
  · exact rch_4_1
  · exact rch_4_2
  · exact rch_4_3
  · exact rch_4_4
private theorem rch_5_0: calch (5,0)=rowValh (5,0):=by decide +kernel
private theorem rch_5_1: calch (5,1)=rowValh (5,1):=by decide +kernel
private theorem rch_5_2: calch (5,2)=rowValh (5,2):=by decide +kernel
private theorem rch_5_3: calch (5,3)=rowValh (5,3):=by decide +kernel
private theorem rch_5_4: calch (5,4)=rowValh (5,4):=by decide +kernel
private theorem rch_5_5: calch (5,5)=rowValh (5,5):=by decide +kernel
private theorem rwh_5 (k:Fin 6):calch (5,k.val)=rowValh (5,k.val):=by
  fin_cases k
  · exact rch_5_0
  · exact rch_5_1
  · exact rch_5_2
  · exact rch_5_3
  · exact rch_5_4
  · exact rch_5_5
private theorem rch_6_0: calch (6,0)=rowValh (6,0):=by decide +kernel
private theorem rch_6_1: calch (6,1)=rowValh (6,1):=by decide +kernel
private theorem rch_6_2: calch (6,2)=rowValh (6,2):=by decide +kernel
private theorem rch_6_3: calch (6,3)=rowValh (6,3):=by decide +kernel
private theorem rch_6_4: calch (6,4)=rowValh (6,4):=by decide +kernel
private theorem rch_6_5: calch (6,5)=rowValh (6,5):=by decide +kernel
private theorem rch_6_6: calch (6,6)=rowValh (6,6):=by decide +kernel
private theorem rwh_6 (k:Fin 7):calch (6,k.val)=rowValh (6,k.val):=by
  fin_cases k
  · exact rch_6_0
  · exact rch_6_1
  · exact rch_6_2
  · exact rch_6_3
  · exact rch_6_4
  · exact rch_6_5
  · exact rch_6_6
private theorem eqh : total modes calch=total modes rowValh:=by
  apply total_congr; rintro ⟨n,k⟩ h;obtain ⟨lo,up,ki⟩:=mode_valid h
  change 0<n at lo;change n≤6 at up;change k≤n at ki;interval_cases n
  · exact rwh_1 ⟨k,by omega⟩
  · exact rwh_2 ⟨k,by omega⟩
  · exact rwh_3 ⟨k,by omega⟩
  · exact rwh_4 ⟨k,by omega⟩
  · exact rwh_5 ⟨k,by omega⟩
  · exact rwh_6 ⟨k,by omega⟩
theorem box_ib6 : ib6 = ⟨⟨1446658144894634458869560,3934204435009480⟩,⟨-3042,3934204435009480⟩⟩ := by
  unfold ib6;have E:total modes (fun j=>total modes (mixed yb tb mb lb j))=total modes calch:=by
    apply total_congr;intro j hj;apply total_congr;intro k hk;exact mx (mode_valid hj) (mode_valid hk)
  rw [E,eqh];decide +kernel

end KS.Stability.ForwardPhase
