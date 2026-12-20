import Main.Grid.CertificateGrid
import Main.Numeric.CertificateData
import Main.Numeric.Interval
import Main.Numeric.Cert.FastLog
import Main.Numeric.Cert.GridIntervals

namespace KomlosConjecture.Numeric.Cert.LVal

open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Numeric.CertificateData
open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.Cert.FastLog
open KomlosConjecture.Numeric.Cert.GridIntervals

set_option maxRecDepth 8192

def LInt_000 : Interval :=
  { lo := 157836622341287851745482156406564, hi := 157836622341287851745482156406989 }
theorem LInt_000_eq : LValRowInterval row000 dxIntList = LInt_000 := by decide +kernel
theorem LInt_000_lo_le : LInt_000.lo ≤ (LValRowInterval row000 dxIntList).lo := by
  rw [LInt_000_eq]
theorem LInt_000_hi_ge : (LValRowInterval row000 dxIntList).hi ≤ LInt_000.hi := by
  rw [LInt_000_eq]

def LInt_001 : Interval :=
  { lo := 156581511217295204943336240601036, hi := 156581511217295204943336240601461 }
theorem LInt_001_eq : LValRowInterval row001 dxIntList = LInt_001 := by decide +kernel
theorem LInt_001_lo_le : LInt_001.lo ≤ (LValRowInterval row001 dxIntList).lo := by
  rw [LInt_001_eq]
theorem LInt_001_hi_ge : (LValRowInterval row001 dxIntList).hi ≤ LInt_001.hi := by
  rw [LInt_001_eq]

def LInt_002 : Interval :=
  { lo := 155341244290223303869023381539008, hi := 155341244290223303869023381539442 }
theorem LInt_002_eq : LValRowInterval row002 dxIntList = LInt_002 := by decide +kernel
theorem LInt_002_lo_le : LInt_002.lo ≤ (LValRowInterval row002 dxIntList).lo := by
  rw [LInt_002_eq]
theorem LInt_002_hi_ge : (LValRowInterval row002 dxIntList).hi ≤ LInt_002.hi := by
  rw [LInt_002_eq]

def LInt_003 : Interval :=
  { lo := 154115157118973641616488932011965, hi := 154115157118973641616488932012395 }
theorem LInt_003_eq : LValRowInterval row003 dxIntList = LInt_003 := by decide +kernel
theorem LInt_003_lo_le : LInt_003.lo ≤ (LValRowInterval row003 dxIntList).lo := by
  rw [LInt_003_eq]
theorem LInt_003_hi_ge : (LValRowInterval row003 dxIntList).hi ≤ LInt_003.hi := by
  rw [LInt_003_eq]

def LInt_004 : Interval :=
  { lo := 152902655805649387753370852780815, hi := 152902655805649387753370852781247 }
theorem LInt_004_eq : LValRowInterval row004 dxIntList = LInt_004 := by decide +kernel
theorem LInt_004_lo_le : LInt_004.lo ≤ (LValRowInterval row004 dxIntList).lo := by
  rw [LInt_004_eq]
theorem LInt_004_hi_ge : (LValRowInterval row004 dxIntList).hi ≤ LInt_004.hi := by
  rw [LInt_004_eq]

def LInt_005 : Interval :=
  { lo := 151703135295266376877633017276541, hi := 151703135295266376877633017276966 }
theorem LInt_005_eq : LValRowInterval row005 dxIntList = LInt_005 := by decide +kernel
theorem LInt_005_lo_le : LInt_005.lo ≤ (LValRowInterval row005 dxIntList).lo := by
  rw [LInt_005_eq]
theorem LInt_005_hi_ge : (LValRowInterval row005 dxIntList).hi ≤ LInt_005.hi := by
  rw [LInt_005_eq]

def LInt_006 : Interval :=
  { lo := 150516072319101327988163948934138, hi := 150516072319101327988163948934561 }
theorem LInt_006_eq : LValRowInterval row006 dxIntList = LInt_006 := by decide +kernel
theorem LInt_006_lo_le : LInt_006.lo ≤ (LValRowInterval row006 dxIntList).lo := by
  rw [LInt_006_eq]
theorem LInt_006_hi_ge : (LValRowInterval row006 dxIntList).hi ≤ LInt_006.hi := by
  rw [LInt_006_eq]

def LInt_007 : Interval :=
  { lo := 149340893893321672135309469214817, hi := 149340893893321672135309469215248 }
theorem LInt_007_eq : LValRowInterval row007 dxIntList = LInt_007 := by decide +kernel
theorem LInt_007_lo_le : LInt_007.lo ≤ (LValRowInterval row007 dxIntList).lo := by
  rw [LInt_007_eq]
theorem LInt_007_hi_ge : (LValRowInterval row007 dxIntList).hi ≤ LInt_007.hi := by
  rw [LInt_007_eq]

def LInt_008 : Interval :=
  { lo := 148177082823328710616391881131172, hi := 148177082823328710616391881131595 }
theorem LInt_008_eq : LValRowInterval row008 dxIntList = LInt_008 := by decide +kernel
theorem LInt_008_lo_le : LInt_008.lo ≤ (LValRowInterval row008 dxIntList).lo := by
  rw [LInt_008_eq]
theorem LInt_008_hi_ge : (LValRowInterval row008 dxIntList).hi ≤ LInt_008.hi := by
  rw [LInt_008_eq]

def LInt_009 : Interval :=
  { lo := 147024143254965131823760747305691, hi := 147024143254965131823760747306133 }
theorem LInt_009_eq : LValRowInterval row009 dxIntList = LInt_009 := by decide +kernel
theorem LInt_009_lo_le : LInt_009.lo ≤ (LValRowInterval row009 dxIntList).lo := by
  rw [LInt_009_eq]
theorem LInt_009_hi_ge : (LValRowInterval row009 dxIntList).hi ≤ LInt_009.hi := by
  rw [LInt_009_eq]

def LInt_010 : Interval :=
  { lo := 145881620366054911313035281988969, hi := 145881620366054911313035281989395 }
theorem LInt_010_eq : LValRowInterval row010 dxIntList = LInt_010 := by decide +kernel
theorem LInt_010_lo_le : LInt_010.lo ≤ (LValRowInterval row010 dxIntList).lo := by
  rw [LInt_010_eq]
theorem LInt_010_hi_ge : (LValRowInterval row010 dxIntList).hi ≤ LInt_010.hi := by
  rw [LInt_010_eq]

def LInt_011 : Interval :=
  { lo := 144749058871110005443962488138242, hi := 144749058871110005443962488138668 }
theorem LInt_011_eq : LValRowInterval row011 dxIntList = LInt_011 := by decide +kernel
theorem LInt_011_lo_le : LInt_011.lo ≤ (LValRowInterval row011 dxIntList).lo := by
  rw [LInt_011_eq]
theorem LInt_011_hi_ge : (LValRowInterval row011 dxIntList).hi ≤ LInt_011.hi := by
  rw [LInt_011_eq]

def LInt_012 : Interval :=
  { lo := 143625998591965505282828943414285, hi := 143625998591965505282828943414725 }
theorem LInt_012_eq : LValRowInterval row012 dxIntList = LInt_012 := by decide +kernel
theorem LInt_012_lo_le : LInt_012.lo ≤ (LValRowInterval row012 dxIntList).lo := by
  rw [LInt_012_eq]
theorem LInt_012_hi_ge : (LValRowInterval row012 dxIntList).hi ≤ LInt_012.hi := by
  rw [LInt_012_eq]

def LInt_013 : Interval :=
  { lo := 142512064842263687952147689486254, hi := 142512064842263687952147689486685 }
theorem LInt_013_eq : LValRowInterval row013 dxIntList = LInt_013 := by decide +kernel
theorem LInt_013_lo_le : LInt_013.lo ≤ (LValRowInterval row013 dxIntList).lo := by
  rw [LInt_013_eq]
theorem LInt_013_hi_ge : (LValRowInterval row013 dxIntList).hi ≤ LInt_013.hi := by
  rw [LInt_013_eq]

def LInt_014 : Interval :=
  { lo := 141406834605667069733693369037328, hi := 141406834605667069733693369037754 }
theorem LInt_014_eq : LValRowInterval row014 dxIntList = LInt_014 := by decide +kernel
theorem LInt_014_lo_le : LInt_014.lo ≤ (LValRowInterval row014 dxIntList).lo := by
  rw [LInt_014_eq]
theorem LInt_014_hi_ge : (LValRowInterval row014 dxIntList).hi ≤ LInt_014.hi := by
  rw [LInt_014_eq]

def LInt_015 : Interval :=
  { lo := 140309937405027206183590865352157, hi := 140309937405027206183590865352588 }
theorem LInt_015_eq : LValRowInterval row015 dxIntList = LInt_015 := by decide +kernel
theorem LInt_015_lo_le : LInt_015.lo ≤ (LValRowInterval row015 dxIntList).lo := by
  rw [LInt_015_eq]
theorem LInt_015_hi_ge : (LValRowInterval row015 dxIntList).hi ≤ LInt_015.hi := by
  rw [LInt_015_eq]

def LInt_016 : Interval :=
  { lo := 139221033983525657883854637625086, hi := 139221033983525657883854637625505 }
theorem LInt_016_eq : LValRowInterval row016 dxIntList = LInt_016 := by decide +kernel
theorem LInt_016_lo_le : LInt_016.lo ≤ (LValRowInterval row016 dxIntList).lo := by
  rw [LInt_016_eq]
theorem LInt_016_hi_ge : (LValRowInterval row016 dxIntList).hi ≤ LInt_016.hi := by
  rw [LInt_016_eq]

def LInt_017 : Interval :=
  { lo := 138139775804442569006653300516050, hi := 138139775804442569006653300516481 }
theorem LInt_017_eq : LValRowInterval row017 dxIntList = LInt_017 := by decide +kernel
theorem LInt_017_lo_le : LInt_017.lo ≤ (LValRowInterval row017 dxIntList).lo := by
  rw [LInt_017_eq]
theorem LInt_017_hi_ge : (LValRowInterval row017 dxIntList).hi ≤ LInt_017.hi := by
  rw [LInt_017_eq]

def LInt_018 : Interval :=
  { lo := 137065848344641202682064926159396, hi := 137065848344641202682064926159824 }
theorem LInt_018_eq : LValRowInterval row018 dxIntList = LInt_018 := by decide +kernel
theorem LInt_018_lo_le : LInt_018.lo ≤ (LValRowInterval row018 dxIntList).lo := by
  rw [LInt_018_eq]
theorem LInt_018_hi_ge : (LValRowInterval row018 dxIntList).hi ≤ LInt_018.hi := by
  rw [LInt_018_eq]

def LInt_019 : Interval :=
  { lo := 135998962203022174810013866529268, hi := 135998962203022174810013866529692 }
theorem LInt_019_eq : LValRowInterval row019 dxIntList = LInt_019 := by decide +kernel
theorem LInt_019_lo_le : LInt_019.lo ≤ (LValRowInterval row019 dxIntList).lo := by
  rw [LInt_019_eq]
theorem LInt_019_hi_ge : (LValRowInterval row019 dxIntList).hi ≤ LInt_019.hi := by
  rw [LInt_019_eq]

def LInt_020 : Interval :=
  { lo := 134938811808475641487428999866163, hi := 134938811808475641487428999866582 }
theorem LInt_020_eq : LValRowInterval row020 dxIntList = LInt_020 := by decide +kernel
theorem LInt_020_lo_le : LInt_020.lo ≤ (LValRowInterval row020 dxIntList).lo := by
  rw [LInt_020_eq]
theorem LInt_020_hi_ge : (LValRowInterval row020 dxIntList).hi ≤ LInt_020.hi := by
  rw [LInt_020_eq]

def LInt_021 : Interval :=
  { lo := 133885141964359522048276825468290, hi := 133885141964359522048276825468707 }
theorem LInt_021_eq : LValRowInterval row021 dxIntList = LInt_021 := by decide +kernel
theorem LInt_021_lo_le : LInt_021.lo ≤ (LValRowInterval row021 dxIntList).lo := by
  rw [LInt_021_eq]
theorem LInt_021_hi_ge : (LValRowInterval row021 dxIntList).hi ≤ LInt_021.hi := by
  rw [LInt_021_eq]

def LInt_022 : Interval :=
  { lo := 132837700902811751123798138645510, hi := 132837700902811751123798138645933 }
theorem LInt_022_eq : LValRowInterval row022 dxIntList = LInt_022 := by decide +kernel
theorem LInt_022_lo_le : LInt_022.lo ≤ (LValRowInterval row022 dxIntList).lo := by
  rw [LInt_022_eq]
theorem LInt_022_hi_ge : (LValRowInterval row022 dxIntList).hi ≤ LInt_022.hi := by
  rw [LInt_022_eq]

def LInt_023 : Interval :=
  { lo := 131796248335034110400693283156327, hi := 131796248335034110400693283156759 }
theorem LInt_023_eq : LValRowInterval row023 dxIntList = LInt_023 := by decide +kernel
theorem LInt_023_lo_le : LInt_023.lo ≤ (LValRowInterval row023 dxIntList).lo := by
  rw [LInt_023_eq]
theorem LInt_023_hi_ge : (LValRowInterval row023 dxIntList).hi ≤ LInt_023.hi := by
  rw [LInt_023_eq]

def LInt_024 : Interval :=
  { lo := 130760588380581784263841584387100, hi := 130760588380581784263841584387520 }
theorem LInt_024_eq : LValRowInterval row024 dxIntList = LInt_024 := by decide +kernel
theorem LInt_024_lo_le : LInt_024.lo ≤ (LValRowInterval row024 dxIntList).lo := by
  rw [LInt_024_eq]
theorem LInt_024_hi_ge : (LValRowInterval row024 dxIntList).hi ≤ LInt_024.hi := by
  rw [LInt_024_eq]

def LInt_025 : Interval :=
  { lo := 129730491673931091298072826078000, hi := 129730491673931091298072826078426 }
theorem LInt_025_eq : LValRowInterval row025 dxIntList = LInt_025 := by decide +kernel
theorem LInt_025_lo_le : LInt_025.lo ≤ (LValRowInterval row025 dxIntList).lo := by
  rw [LInt_025_eq]
theorem LInt_025_hi_ge : (LValRowInterval row025 dxIntList).hi ≤ LInt_025.hi := by
  rw [LInt_025_eq]

def LInt_026 : Interval :=
  { lo := 128705787713132271408554310018975, hi := 128705787713132271408554310019382 }
theorem LInt_026_eq : LValRowInterval row026 dxIntList = LInt_026 := by decide +kernel
theorem LInt_026_lo_le : LInt_026.lo ≤ (LValRowInterval row026 dxIntList).lo := by
  rw [LInt_026_eq]
theorem LInt_026_hi_ge : (LValRowInterval row026 dxIntList).hi ≤ LInt_026.hi := by
  rw [LInt_026_eq]

def LInt_027 : Interval :=
  { lo := 127686310525251627191838579997068, hi := 127686310525251627191838579997488 }
theorem LInt_027_eq : LValRowInterval row027 dxIntList = LInt_027 := by decide +kernel
theorem LInt_027_lo_le : LInt_027.lo ≤ (LValRowInterval row027 dxIntList).lo := by
  rw [LInt_027_eq]
theorem LInt_027_hi_ge : (LValRowInterval row027 dxIntList).hi ≤ LInt_027.hi := by
  rw [LInt_027_eq]

def LInt_028 : Interval :=
  { lo := 126671885838816719072973399543429, hi := 126671885838816719072973399543852 }
theorem LInt_028_eq : LValRowInterval row028 dxIntList = LInt_028 := by decide +kernel
theorem LInt_028_lo_le : LInt_028.lo ≤ (LValRowInterval row028 dxIntList).lo := by
  rw [LInt_028_eq]
theorem LInt_028_hi_ge : (LValRowInterval row028 dxIntList).hi ≤ LInt_028.hi := by
  rw [LInt_028_eq]

def LInt_029 : Interval :=
  { lo := 125662378503081331704231212465638, hi := 125662378503081331704231212466060 }
theorem LInt_029_eq : LValRowInterval row029 dxIntList = LInt_029 := by decide +kernel
theorem LInt_029_lo_le : LInt_029.lo ≤ (LValRowInterval row029 dxIntList).lo := by
  rw [LInt_029_eq]
theorem LInt_029_hi_ge : (LValRowInterval row029 dxIntList).hi ≤ LInt_029.hi := by
  rw [LInt_029_eq]

def LInt_030 : Interval :=
  { lo := 124657675385757098956480393410996, hi := 124657675385757098956480393411406 }
theorem LInt_030_eq : LValRowInterval row030 dxIntList = LInt_030 := by decide +kernel
theorem LInt_030_lo_le : LInt_030.lo ≤ (LValRowInterval row030 dxIntList).lo := by
  rw [LInt_030_eq]
theorem LInt_030_hi_ge : (LValRowInterval row030 dxIntList).hi ≤ LInt_030.hi := by
  rw [LInt_030_eq]

def LInt_031 : Interval :=
  { lo := 123657638921655186656056317614758, hi := 123657638921655186656056317615180 }
theorem LInt_031_eq : LValRowInterval row031 dxIntList = LInt_031 := by decide +kernel
theorem LInt_031_lo_le : LInt_031.lo ≤ (LValRowInterval row031 dxIntList).lo := by
  rw [LInt_031_eq]
theorem LInt_031_hi_ge : (LValRowInterval row031 dxIntList).hi ≤ LInt_031.hi := by
  rw [LInt_031_eq]

def LInt_032 : Interval :=
  { lo := 122662174462929265574492434462563, hi := 122662174462929265574492434462976 }
theorem LInt_032_eq : LValRowInterval row032 dxIntList = LInt_032 := by decide +kernel
theorem LInt_032_lo_le : LInt_032.lo ≤ (LValRowInterval row032 dxIntList).lo := by
  rw [LInt_032_eq]
theorem LInt_032_hi_ge : (LValRowInterval row032 dxIntList).hi ≤ LInt_032.hi := by
  rw [LInt_032_eq]

def LInt_033 : Interval :=
  { lo := 121671212622370226273737736114033, hi := 121671212622370226273737736114453 }
theorem LInt_033_eq : LValRowInterval row033 dxIntList = LInt_033 := by decide +kernel
theorem LInt_033_lo_le : LInt_033.lo ≤ (LValRowInterval row033 dxIntList).lo := by
  rw [LInt_033_eq]
theorem LInt_033_hi_ge : (LValRowInterval row033 dxIntList).hi ≤ LInt_033.hi := by
  rw [LInt_033_eq]

def LInt_034 : Interval :=
  { lo := 120684669489644510707226736264901, hi := 120684669489644510707226736265326 }
theorem LInt_034_eq : LValRowInterval row034 dxIntList = LInt_034 := by decide +kernel
theorem LInt_034_lo_le : LInt_034.lo ≤ (LValRowInterval row034 dxIntList).lo := by
  rw [LInt_034_eq]
theorem LInt_034_hi_ge : (LValRowInterval row034 dxIntList).hi ≤ LInt_034.hi := by
  rw [LInt_034_eq]

def LInt_035 : Interval :=
  { lo := 119702449087384133330507131330089, hi := 119702449087384133330507131330508 }
theorem LInt_035_eq : LValRowInterval row035 dxIntList = LInt_035 := by decide +kernel
theorem LInt_035_lo_le : LInt_035.lo ≤ (LValRowInterval row035 dxIntList).lo := by
  rw [LInt_035_eq]
theorem LInt_035_hi_ge : (LValRowInterval row035 dxIntList).hi ≤ LInt_035.hi := by
  rw [LInt_035_eq]

def LInt_036 : Interval :=
  { lo := 118724550615875087431069078466142, hi := 118724550615875087431069078466547 }
theorem LInt_036_eq : LValRowInterval row036 dxIntList = LInt_036 := by decide +kernel
theorem LInt_036_lo_le : LInt_036.lo ≤ (LValRowInterval row036 dxIntList).lo := by
  rw [LInt_036_eq]
theorem LInt_036_hi_ge : (LValRowInterval row036 dxIntList).hi ≤ LInt_036.hi := by
  rw [LInt_036_eq]

def LInt_037 : Interval :=
  { lo := 117750892110880795945856617850876, hi := 117750892110880795945856617851293 }
theorem LInt_037_eq : LValRowInterval row037 dxIntList = LInt_037 := by decide +kernel
theorem LInt_037_lo_le : LInt_037.lo ≤ (LValRowInterval row037 dxIntList).lo := by
  rw [LInt_037_eq]
theorem LInt_037_hi_ge : (LValRowInterval row037 dxIntList).hi ≤ LInt_037.hi := by
  rw [LInt_037_eq]

def LInt_038 : Interval :=
  { lo := 116781497483410764847712669779955, hi := 116781497483410764847712669780369 }
theorem LInt_038_eq : LValRowInterval row038 dxIntList = LInt_038 := by decide +kernel
theorem LInt_038_lo_le : LInt_038.lo ≤ (LValRowInterval row038 dxIntList).lo := by
  rw [LInt_038_eq]
theorem LInt_038_hi_ge : (LValRowInterval row038 dxIntList).hi ≤ LInt_038.hi := by
  rw [LInt_038_eq]

def LInt_039 : Interval :=
  { lo := 115816300992062937129868151281529, hi := 115816300992062937129868151281951 }
theorem LInt_039_eq : LValRowInterval row039 dxIntList = LInt_039 := by decide +kernel
theorem LInt_039_lo_le : LInt_039.lo ≤ (LValRowInterval row039 dxIntList).lo := by
  rw [LInt_039_eq]
theorem LInt_039_hi_ge : (LValRowInterval row039 dxIntList).hi ≤ LInt_039.hi := by
  rw [LInt_039_eq]

def LInt_040 : Interval :=
  { lo := 114855322812374365107010460808529, hi := 114855322812374365107010460808947 }
theorem LInt_040_eq : LValRowInterval row040 dxIntList = LInt_040 := by decide +kernel
theorem LInt_040_lo_le : LInt_040.lo ≤ (LValRowInterval row040 dxIntList).lo := by
  rw [LInt_040_eq]
theorem LInt_040_hi_ge : (LValRowInterval row040 dxIntList).hi ≤ LInt_040.hi := by
  rw [LInt_040_eq]

def LInt_041 : Interval :=
  { lo := 113898579778302032999736244511638, hi := 113898579778302032999736244512051 }
theorem LInt_041_eq : LValRowInterval row041 dxIntList = LInt_041 := by decide +kernel
theorem LInt_041_lo_le : LInt_041.lo ≤ (LValRowInterval row041 dxIntList).lo := by
  rw [LInt_041_eq]
theorem LInt_041_hi_ge : (LValRowInterval row041 dxIntList).hi ≤ LInt_041.hi := by
  rw [LInt_041_eq]

def LInt_042 : Interval :=
  { lo := 112946047957205023677024877871125, hi := 112946047957205023677024877871544 }
theorem LInt_042_eq : LValRowInterval row042 dxIntList = LInt_042 := by decide +kernel
theorem LInt_042_lo_le : LInt_042.lo ≤ (LValRowInterval row042 dxIntList).lo := by
  rw [LInt_042_eq]
theorem LInt_042_hi_ge : (LValRowInterval row042 dxIntList).hi ≤ LInt_042.hi := by
  rw [LInt_042_eq]

def LInt_043 : Interval :=
  { lo := 111997775502423269366808310948081, hi := 111997775502423269366808310948508 }
theorem LInt_043_eq : LValRowInterval row043 dxIntList = LInt_043 := by decide +kernel
theorem LInt_043_lo_le : LInt_043.lo ≤ (LValRowInterval row043 dxIntList).lo := by
  rw [LInt_043_eq]
theorem LInt_043_hi_ge : (LValRowInterval row043 dxIntList).hi ≤ LInt_043.hi := by
  rw [LInt_043_eq]

def LInt_044 : Interval :=
  { lo := 111053808532276683492349812487201, hi := 111053808532276683492349812487606 }
theorem LInt_044_eq : LValRowInterval row044 dxIntList = LInt_044 := by decide +kernel
theorem LInt_044_lo_le : LInt_044.lo ≤ (LValRowInterval row044 dxIntList).lo := by
  rw [LInt_044_eq]
theorem LInt_044_hi_ge : (LValRowInterval row044 dxIntList).hi ≤ LInt_044.hi := by
  rw [LInt_044_eq]

def LInt_045 : Interval :=
  { lo := 110114166361733263036303109504577, hi := 110114166361733263036303109504990 }
theorem LInt_045_eq : LValRowInterval row045 dxIntList = LInt_045 := by decide +kernel
theorem LInt_045_lo_le : LInt_045.lo ≤ (LValRowInterval row045 dxIntList).lo := by
  rw [LInt_045_eq]
theorem LInt_045_hi_ge : (LValRowInterval row045 dxIntList).hi ≤ LInt_045.hi := by
  rw [LInt_045_eq]

def LInt_046 : Interval :=
  { lo := 109178902117606659302675080364536, hi := 109178902117606659302675080364946 }
theorem LInt_046_eq : LValRowInterval row046 dxIntList = LInt_046 := by decide +kernel
theorem LInt_046_lo_le : LInt_046.lo ≤ (LValRowInterval row046 dxIntList).lo := by
  rw [LInt_046_eq]
theorem LInt_046_hi_ge : (LValRowInterval row046 dxIntList).hi ≤ LInt_046.hi := by
  rw [LInt_046_eq]

def LInt_047 : Interval :=
  { lo := 108248087769465195189162561520200, hi := 108248087769465195189162561520626 }
theorem LInt_047_eq : LValRowInterval row047 dxIntList = LInt_047 := by decide +kernel
theorem LInt_047_lo_le : LInt_047.lo ≤ (LValRowInterval row047 dxIntList).lo := by
  rw [LInt_047_eq]
theorem LInt_047_hi_ge : (LValRowInterval row047 dxIntList).hi ≤ LInt_047.hi := by
  rw [LInt_047_eq]

def LInt_048 : Interval :=
  { lo := 107321800996780014355085137897352, hi := 107321800996780014355085137897762 }
theorem LInt_048_eq : LValRowInterval row048 dxIntList = LInt_048 := by decide +kernel
theorem LInt_048_lo_le : LInt_048.lo ≤ (LValRowInterval row048 dxIntList).lo := by
  rw [LInt_048_eq]
theorem LInt_048_hi_ge : (LValRowInterval row048 dxIntList).hi ≤ LInt_048.hi := by
  rw [LInt_048_eq]

def LInt_049 : Interval :=
  { lo := 106400064170444340584112870511184, hi := 106400064170444340584112870511588 }
theorem LInt_049_eq : LValRowInterval row049 dxIntList = LInt_049 := by decide +kernel
theorem LInt_049_lo_le : LInt_049.lo ≤ (LValRowInterval row049 dxIntList).lo := by
  rw [LInt_049_eq]
theorem LInt_049_hi_ge : (LValRowInterval row049 dxIntList).hi ≤ LInt_049.hi := by
  rw [LInt_049_eq]

def LInt_050 : Interval :=
  { lo := 105483006350008295956976832551619, hi := 105483006350008295956976832552030 }
theorem LInt_050_eq : LValRowInterval row050 dxIntList = LInt_050 := by decide +kernel
theorem LInt_050_lo_le : LInt_050.lo ≤ (LValRowInterval row050 dxIntList).lo := by
  rw [LInt_050_eq]
theorem LInt_050_hi_ge : (LValRowInterval row050 dxIntList).hi ≤ LInt_050.hi := by
  rw [LInt_050_eq]

def LInt_051 : Interval :=
  { lo := 104570700921973637606568389747641, hi := 104570700921973637606568389748055 }
theorem LInt_051_eq : LValRowInterval row051 dxIntList = LInt_051 := by decide +kernel
theorem LInt_051_lo_le : LInt_051.lo ≤ (LValRowInterval row051 dxIntList).lo := by
  rw [LInt_051_eq]
theorem LInt_051_hi_ge : (LValRowInterval row051 dxIntList).hi ≤ LInt_051.hi := by
  rw [LInt_051_eq]

def LInt_052 : Interval :=
  { lo := 103663219049663566691035111648058, hi := 103663219049663566691035111648474 }
theorem LInt_052_eq : LValRowInterval row052 dxIntList = LInt_052 := by decide +kernel
theorem LInt_052_lo_le : LInt_052.lo ≤ (LValRowInterval row052 dxIntList).lo := by
  rw [LInt_052_eq]
theorem LInt_052_hi_ge : (LValRowInterval row052 dxIntList).hi ≤ LInt_052.hi := by
  rw [LInt_052_eq]

def LInt_053 : Interval :=
  { lo := 102760691477445967825020194515458, hi := 102760691477445967825020194515862 }
theorem LInt_053_eq : LValRowInterval row053 dxIntList = LInt_053 := by decide +kernel
theorem LInt_053_lo_le : LInt_053.lo ≤ (LValRowInterval row053 dxIntList).lo := by
  rw [LInt_053_eq]
theorem LInt_053_hi_ge : (LValRowInterval row053 dxIntList).hi ≤ LInt_053.hi := by
  rw [LInt_053_eq]

def LInt_054 : Interval :=
  { lo := 101863189786554924576635583192581, hi := 101863189786554924576635583192989 }
theorem LInt_054_eq : LValRowInterval row054 dxIntList = LInt_054 := by decide +kernel
theorem LInt_054_lo_le : LInt_054.lo ≤ (LValRowInterval row054 dxIntList).lo := by
  rw [LInt_054_eq]
theorem LInt_054_hi_ge : (LValRowInterval row054 dxIntList).hi ≤ LInt_054.hi := by
  rw [LInt_054_eq]

def LInt_055 : Interval :=
  { lo := 100970837082254432039894122028039, hi := 100970837082254432039894122028445 }
theorem LInt_055_eq : LValRowInterval row055 dxIntList = LInt_055 := by decide +kernel
theorem LInt_055_lo_le : LInt_055.lo ≤ (LValRowInterval row055 dxIntList).lo := by
  rw [LInt_055_eq]
theorem LInt_055_hi_ge : (LValRowInterval row055 dxIntList).hi ≤ LInt_055.hi := by
  rw [LInt_055_eq]

def LInt_056 : Interval :=
  { lo := 100083722250176400766491271474600, hi := 100083722250176400766491271475010 }
theorem LInt_056_eq : LValRowInterval row056 dxIntList = LInt_056 := by decide +kernel
theorem LInt_056_lo_le : LInt_056.lo ≤ (LValRowInterval row056 dxIntList).lo := by
  rw [LInt_056_eq]
theorem LInt_056_hi_ge : (LValRowInterval row056 dxIntList).hi ≤ LInt_056.hi := by
  rw [LInt_056_eq]

def LInt_057 : Interval :=
  { lo := 99201992029549614852075158167360, hi := 99201992029549614852075158167771 }
theorem LInt_057_eq : LValRowInterval row057 dxIntList = LInt_057 := by decide +kernel
theorem LInt_057_lo_le : LInt_057.lo ≤ (LValRowInterval row057 dxIntList).lo := by
  rw [LInt_057_eq]
theorem LInt_057_hi_ge : (LValRowInterval row057 dxIntList).hi ≤ LInt_057.hi := by
  rw [LInt_057_eq]

def LInt_058 : Interval :=
  { lo := 98325723938634126587144953550691, hi := 98325723938634126587144953551101 }
theorem LInt_058_eq : LValRowInterval row058 dxIntList = LInt_058 := by decide +kernel
theorem LInt_058_lo_le : LInt_058.lo ≤ (LValRowInterval row058 dxIntList).lo := by
  rw [LInt_058_eq]
theorem LInt_058_hi_ge : (LValRowInterval row058 dxIntList).hi ≤ LInt_058.hi := by
  rw [LInt_058_eq]

def LInt_059 : Interval :=
  { lo := 97455070202419517064628171972614, hi := 97455070202419517064628171973014 }
theorem LInt_059_eq : LValRowInterval row059 dxIntList = LInt_059 := by decide +kernel
theorem LInt_059_lo_le : LInt_059.lo ≤ (LValRowInterval row059 dxIntList).lo := by
  rw [LInt_059_eq]
theorem LInt_059_hi_ge : (LValRowInterval row059 dxIntList).hi ≤ LInt_059.hi := by
  rw [LInt_059_eq]

def LInt_060 : Interval :=
  { lo := 96590145338638530874499352240317, hi := 96590145338638530874499352240734 }
theorem LInt_060_eq : LValRowInterval row060 dxIntList = LInt_060 := by decide +kernel
theorem LInt_060_lo_le : LInt_060.lo ≤ (LValRowInterval row060 dxIntList).lo := by
  rw [LInt_060_eq]
theorem LInt_060_hi_ge : (LValRowInterval row060 dxIntList).hi ≤ LInt_060.hi := by
  rw [LInt_060_eq]

def LInt_061 : Interval :=
  { lo := 95731032235028861452449874315879, hi := 95731032235028861452449874316283 }
theorem LInt_061_eq : LValRowInterval row061 dxIntList = LInt_061 := by decide +kernel
theorem LInt_061_lo_le : LInt_061.lo ≤ (LValRowInterval row061 dxIntList).lo := by
  rw [LInt_061_eq]
theorem LInt_061_hi_ge : (LValRowInterval row061 dxIntList).hi ≤ LInt_061.hi := by
  rw [LInt_061_eq]

def LInt_062 : Interval :=
  { lo := 94877880787377920376174172199512, hi := 94877880787377920376174172199923 }
theorem LInt_062_eq : LValRowInterval row062 dxIntList = LInt_062 := by decide +kernel
theorem LInt_062_lo_le : LInt_062.lo ≤ (LValRowInterval row062 dxIntList).lo := by
  rw [LInt_062_eq]
theorem LInt_062_hi_ge : (LValRowInterval row062 dxIntList).hi ≤ LInt_062.hi := by
  rw [LInt_062_eq]

def LInt_063 : Interval :=
  { lo := 94030827857609360111438476769416, hi := 94030827857609360111438476769833 }
theorem LInt_063_eq : LValRowInterval row063 dxIntList = LInt_063 := by decide +kernel
theorem LInt_063_lo_le : LInt_063.lo ≤ (LValRowInterval row063 dxIntList).lo := by
  rw [LInt_063_eq]
theorem LInt_063_hi_ge : (LValRowInterval row063 dxIntList).hi ≤ LInt_063.hi := by
  rw [LInt_063_eq]

def LInt_064 : Interval :=
  { lo := 93189953643110142623983047929481, hi := 93189953643110142623983047929884 }
theorem LInt_064_eq : LValRowInterval row064 dxIntList = LInt_064 := by decide +kernel
theorem LInt_064_lo_le : LInt_064.lo ≤ (LValRowInterval row064 dxIntList).lo := by
  rw [LInt_064_eq]
theorem LInt_064_hi_ge : (LValRowInterval row064 dxIntList).hi ≤ LInt_064.hi := by
  rw [LInt_064_eq]

def LInt_065 : Interval :=
  { lo := 92355392885361841973557535659053, hi := 92355392885361841973557535659470 }
theorem LInt_065_eq : LValRowInterval row065 dxIntList = LInt_065 := by decide +kernel
theorem LInt_065_lo_le : LInt_065.lo ≤ (LValRowInterval row065 dxIntList).lo := by
  rw [LInt_065_eq]
theorem LInt_065_hi_ge : (LValRowInterval row065 dxIntList).hi ≤ LInt_065.hi := by
  rw [LInt_065_eq]

def LInt_066 : Interval :=
  { lo := 91527273845339891340368876669617, hi := 91527273845339891340368876670021 }
theorem LInt_066_eq : LValRowInterval row066 dxIntList = LInt_066 := by decide +kernel
theorem LInt_066_lo_le : LInt_066.lo ≤ (LValRowInterval row066 dxIntList).lo := by
  rw [LInt_066_eq]
theorem LInt_066_hi_ge : (LValRowInterval row066 dxIntList).hi ≤ LInt_066.hi := by
  rw [LInt_066_eq]

def LInt_067 : Interval :=
  { lo := 90705716761562916768805364644623, hi := 90705716761562916768805364645033 }
theorem LInt_067_eq : LValRowInterval row067 dxIntList = LInt_067 := by decide +kernel
theorem LInt_067_lo_le : LInt_067.lo ≤ (LValRowInterval row067 dxIntList).lo := by
  rw [LInt_067_eq]
theorem LInt_067_hi_ge : (LValRowInterval row067 dxIntList).hi ≤ LInt_067.hi := by
  rw [LInt_067_eq]

def LInt_068 : Interval :=
  { lo := 89890803253136637281528535067853, hi := 89890803253136637281528535068258 }
theorem LInt_068_eq : LValRowInterval row068 dxIntList = LInt_068 := by decide +kernel
theorem LInt_068_lo_le : LInt_068.lo ≤ (LValRowInterval row068 dxIntList).lo := by
  rw [LInt_068_eq]
theorem LInt_068_hi_ge : (LValRowInterval row068 dxIntList).hi ≤ LInt_068.hi := by
  rw [LInt_068_eq]

def LInt_069 : Interval :=
  { lo := 89082691545411830584284948325137, hi := 89082691545411830584284948325548 }
theorem LInt_069_eq : LValRowInterval row069 dxIntList = LInt_069 := by decide +kernel
theorem LInt_069_lo_le : LInt_069.lo ≤ (LValRowInterval row069 dxIntList).lo := by
  rw [LInt_069_eq]
theorem LInt_069_hi_ge : (LValRowInterval row069 dxIntList).hi ≤ LInt_069.hi := by
  rw [LInt_069_eq]

def LInt_070 : Interval :=
  { lo := 88281464091840518876791546767637, hi := 88281464091840518876791546768055 }
theorem LInt_070_eq : LValRowInterval row070 dxIntList = LInt_070 := by decide +kernel
theorem LInt_070_lo_le : LInt_070.lo ≤ (LValRowInterval row070 dxIntList).lo := by
  rw [LInt_070_eq]
theorem LInt_070_hi_ge : (LValRowInterval row070 dxIntList).hi ≤ LInt_070.hi := by
  rw [LInt_070_eq]

def LInt_071 : Interval :=
  { lo := 87487242343515352870440087986963, hi := 87487242343515352870440087987359 }
theorem LInt_071_eq : LValRowInterval row071 dxIntList = LInt_071 := by decide +kernel
theorem LInt_071_lo_le : LInt_071.lo ≤ (LValRowInterval row071 dxIntList).lo := by
  rw [LInt_071_eq]
theorem LInt_071_hi_ge : (LValRowInterval row071 dxIntList).hi ≤ LInt_071.hi := by
  rw [LInt_071_eq]

def LInt_072 : Interval :=
  { lo := 86700097080825849559653143371176, hi := 86700097080825849559653143371595 }
theorem LInt_072_eq : LValRowInterval row072 dxIntList = LInt_072 := by decide +kernel
theorem LInt_072_lo_le : LInt_072.lo ≤ (LValRowInterval row072 dxIntList).lo := by
  rw [LInt_072_eq]
theorem LInt_072_hi_ge : (LValRowInterval row072 dxIntList).hi ≤ LInt_072.hi := by
  rw [LInt_072_eq]

def LInt_073 : Interval :=
  { lo := 85920159029250711333046906173304, hi := 85920159029250711333046906173700 }
theorem LInt_073_eq : LValRowInterval row073 dxIntList = LInt_073 := by decide +kernel
theorem LInt_073_lo_le : LInt_073.lo ≤ (LValRowInterval row073 dxIntList).lo := by
  rw [LInt_073_eq]
theorem LInt_073_hi_ge : (LValRowInterval row073 dxIntList).hi ≤ LInt_073.hi := by
  rw [LInt_073_eq]

def LInt_074 : Interval :=
  { lo := 85147499018842516578151141584083, hi := 85147499018842516578151141584480 }
theorem LInt_074_eq : LValRowInterval row074 dxIntList = LInt_074 := by decide +kernel
theorem LInt_074_lo_le : LInt_074.lo ≤ (LValRowInterval row074 dxIntList).lo := by
  rw [LInt_074_eq]
theorem LInt_074_hi_ge : (LValRowInterval row074 dxIntList).hi ≤ LInt_074.hi := by
  rw [LInt_074_eq]

def LInt_075 : Interval :=
  { lo := 84382230890657436178097532254767, hi := 84382230890657436178097532255173 }
theorem LInt_075_eq : LValRowInterval row075 dxIntList = LInt_075 := by decide +kernel
theorem LInt_075_lo_le : LInt_075.lo ≤ (LValRowInterval row075 dxIntList).lo := by
  rw [LInt_075_eq]
theorem LInt_075_hi_ge : (LValRowInterval row075 dxIntList).hi ≤ LInt_075.hi := by
  rw [LInt_075_eq]

def LInt_076 : Interval :=
  { lo := 83624403650254757110365271905494, hi := 83624403650254757110365271905890 }
theorem LInt_076_eq : LValRowInterval row076 dxIntList = LInt_076 := by decide +kernel
theorem LInt_076_lo_le : LInt_076.lo ≤ (LValRowInterval row076 dxIntList).lo := by
  rw [LInt_076_eq]
theorem LInt_076_hi_ge : (LValRowInterval row076 dxIntList).hi ≤ LInt_076.hi := by
  rw [LInt_076_eq]

def LInt_077 : Interval :=
  { lo := 82874099228773048821546947222873, hi := 82874099228773048821546947223275 }
theorem LInt_077_eq : LValRowInterval row077 dxIntList = LInt_077 := by decide +kernel
theorem LInt_077_lo_le : LInt_077.lo ≤ (LValRowInterval row077 dxIntList).lo := by
  rw [LInt_077_eq]
theorem LInt_077_hi_ge : (LValRowInterval row077 dxIntList).hi ≤ LInt_077.hi := by
  rw [LInt_077_eq]

def LInt_078 : Interval :=
  { lo := 82131390308697000254107754374039, hi := 82131390308697000254107754374437 }
theorem LInt_078_eq : LValRowInterval row078 dxIntList = LInt_078 := by decide +kernel
theorem LInt_078_lo_le : LInt_078.lo ≤ (LValRowInterval row078 dxIntList).lo := by
  rw [LInt_078_eq]
theorem LInt_078_hi_ge : (LValRowInterval row078 dxIntList).hi ≤ LInt_078.hi := by
  rw [LInt_078_eq]

def LInt_079 : Interval :=
  { lo := 81396348104406589136404568673574, hi := 81396348104406589136404568673971 }
theorem LInt_079_eq : LValRowInterval row079 dxIntList = LInt_079 := by decide +kernel
theorem LInt_079_lo_le : LInt_079.lo ≤ (LValRowInterval row079 dxIntList).lo := by
  rw [LInt_079_eq]
theorem LInt_079_hi_ge : (LValRowInterval row079 dxIntList).hi ≤ LInt_079.hi := by
  rw [LInt_079_eq]

def LInt_080 : Interval :=
  { lo := 80669010761165284244618792757583, hi := 80669010761165284244618792757993 }
theorem LInt_080_eq : LValRowInterval row080 dxIntList = LInt_080 := by decide +kernel
theorem LInt_080_lo_le : LInt_080.lo ≤ (LValRowInterval row080 dxIntList).lo := by
  rw [LInt_080_eq]
theorem LInt_080_hi_ge : (LValRowInterval row080 dxIntList).hi ≤ LInt_080.hi := by
  rw [LInt_080_eq]

def LInt_081 : Interval :=
  { lo := 79949482646508345531230819023463, hi := 79949482646508345531230819023865 }
theorem LInt_081_eq : LValRowInterval row081 dxIntList = LInt_081 := by decide +kernel
theorem LInt_081_lo_le : LInt_081.lo ≤ (LValRowInterval row081 dxIntList).lo := by
  rw [LInt_081_eq]
theorem LInt_081_hi_ge : (LValRowInterval row081 dxIntList).hi ≤ LInt_081.hi := by
  rw [LInt_081_eq]

def LInt_082 : Interval :=
  { lo := 79237752719615388088017895840347, hi := 79237752719615388088017895840745 }
theorem LInt_082_eq : LValRowInterval row082 dxIntList = LInt_082 := by decide +kernel
theorem LInt_082_lo_le : LInt_082.lo ≤ (LValRowInterval row082 dxIntList).lo := by
  rw [LInt_082_eq]
theorem LInt_082_hi_ge : (LValRowInterval row082 dxIntList).hi ≤ LInt_082.hi := by
  rw [LInt_082_eq]

def LInt_083 : Interval :=
  { lo := 78533877999427897901294457261571, hi := 78533877999427897901294457261972 }
theorem LInt_083_eq : LValRowInterval row083 dxIntList = LInt_083 := by decide +kernel
theorem LInt_083_lo_le : LInt_083.lo ≤ (LValRowInterval row083 dxIntList).lo := by
  rw [LInt_083_eq]
theorem LInt_083_hi_ge : (LValRowInterval row083 dxIntList).hi ≤ LInt_083.hi := by
  rw [LInt_083_eq]

def LInt_084 : Interval :=
  { lo := 77837883198333315570186525149718, hi := 77837883198333315570186525150116 }
theorem LInt_084_eq : LValRowInterval row084 dxIntList = LInt_084 := by decide +kernel
theorem LInt_084_lo_le : LInt_084.lo ≤ (LValRowInterval row084 dxIntList).lo := by
  rw [LInt_084_eq]
theorem LInt_084_hi_ge : (LValRowInterval row084 dxIntList).hi ≤ LInt_084.hi := by
  rw [LInt_084_eq]

def LInt_085 : Interval :=
  { lo := 77149800491364304744080716056478, hi := 77149800491364304744080716056891 }
theorem LInt_085_eq : LValRowInterval row085 dxIntList = LInt_085 := by decide +kernel
theorem LInt_085_lo_le : LInt_085.lo ≤ (LValRowInterval row085 dxIntList).lo := by
  rw [LInt_085_eq]
theorem LInt_085_hi_ge : (LValRowInterval row085 dxIntList).hi ≤ LInt_085.hi := by
  rw [LInt_085_eq]

def LInt_086 : Interval :=
  { lo := 76469638090751034343600625539166, hi := 76469638090751034343600625539563 }
theorem LInt_086_eq : LValRowInterval row086 dxIntList = LInt_086 := by decide +kernel
theorem LInt_086_lo_le : LInt_086.lo ≤ (LValRowInterval row086 dxIntList).lo := by
  rw [LInt_086_eq]
theorem LInt_086_hi_ge : (LValRowInterval row086 dxIntList).hi ≤ LInt_086.hi := by
  rw [LInt_086_eq]

def LInt_087 : Interval :=
  { lo := 75797402764050826323506742336703, hi := 75797402764050826323506742337097 }
theorem LInt_087_eq : LValRowInterval row087 dxIntList = LInt_087 := by decide +kernel
theorem LInt_087_lo_le : LInt_087.lo ≤ (LValRowInterval row087 dxIntList).lo := by
  rw [LInt_087_eq]
theorem LInt_087_hi_ge : (LValRowInterval row087 dxIntList).hi ≤ LInt_087.hi := by
  rw [LInt_087_eq]

def LInt_088 : Interval :=
  { lo := 75133096177163722288254776670899, hi := 75133096177163722288254776671287 }
theorem LInt_088_eq : LValRowInterval row088 dxIntList = LInt_088 := by decide +kernel
theorem LInt_088_lo_le : LInt_088.lo ≤ (LValRowInterval row088 dxIntList).lo := by
  rw [LInt_088_eq]
theorem LInt_088_hi_ge : (LValRowInterval row088 dxIntList).hi ≤ LInt_088.hi := by
  rw [LInt_088_eq]

def LInt_089 : Interval :=
  { lo := 74476715001911146500553164015288, hi := 74476715001911146500553164015672 }
theorem LInt_089_eq : LValRowInterval row089 dxIntList = LInt_089 := by decide +kernel
theorem LInt_089_lo_le : LInt_089.lo ≤ (LValRowInterval row089 dxIntList).lo := by
  rw [LInt_089_eq]
theorem LInt_089_hi_ge : (LValRowInterval row089 dxIntList).hi ≤ LInt_089.hi := by
  rw [LInt_089_eq]

def LInt_090 : Interval :=
  { lo := 73828229124592681532215363562405, hi := 73828229124592681532215363562801 }
theorem LInt_090_eq : LValRowInterval row090 dxIntList = LInt_090 := by decide +kernel
theorem LInt_090_lo_le : LInt_090.lo ≤ (LValRowInterval row090 dxIntList).lo := by
  rw [LInt_090_eq]
theorem LInt_090_hi_ge : (LValRowInterval row090 dxIntList).hi ≤ LInt_090.hi := by
  rw [LInt_090_eq]

def LInt_091 : Interval :=
  { lo := 73187646995417999783919567170738, hi := 73187646995417999783919567171124 }
theorem LInt_091_eq : LValRowInterval row091 dxIntList = LInt_091 := by decide +kernel
theorem LInt_091_lo_le : LInt_091.lo ≤ (LValRowInterval row091 dxIntList).lo := by
  rw [LInt_091_eq]
theorem LInt_091_hi_ge : (LValRowInterval row091 dxIntList).hi ≤ LInt_091.hi := by
  rw [LInt_091_eq]

def LInt_092 : Interval :=
  { lo := 72554923606940204884567230992691, hi := 72554923606940204884567230993087 }
theorem LInt_092_eq : LValRowInterval row092 dxIntList = LInt_092 := by decide +kernel
theorem LInt_092_lo_le : LInt_092.lo ≤ (LValRowInterval row092 dxIntList).lo := by
  rw [LInt_092_eq]
theorem LInt_092_hi_ge : (LValRowInterval row092 dxIntList).hi ≤ LInt_092.hi := by
  rw [LInt_092_eq]

def LInt_093 : Interval :=
  { lo := 71930036885043003821864941468751, hi := 71930036885043003821864941469143 }
theorem LInt_093_eq : LValRowInterval row093 dxIntList = LInt_093 := by decide +kernel
theorem LInt_093_lo_le : LInt_093.lo ≤ (LValRowInterval row093 dxIntList).lo := by
  rw [LInt_093_eq]
theorem LInt_093_hi_ge : (LValRowInterval row093 dxIntList).hi ≤ LInt_093.hi := by
  rw [LInt_093_eq]

def LInt_094 : Interval :=
  { lo := 71312939729508021821717069704138, hi := 71312939729508021821717069704541 }
theorem LInt_094_eq : LValRowInterval row094 dxIntList = LInt_094 := by decide +kernel
theorem LInt_094_lo_le : LInt_094.lo ≤ (LValRowInterval row094 dxIntList).lo := by
  rw [LInt_094_eq]
theorem LInt_094_hi_ge : (LValRowInterval row094 dxIntList).hi ≤ LInt_094.hi := by
  rw [LInt_094_eq]

def LInt_095 : Interval :=
  { lo := 70703609901945684628463699529005, hi := 70703609901945684628463699529406 }
theorem LInt_095_eq : LValRowInterval row095 dxIntList = LInt_095 := by decide +kernel
theorem LInt_095_lo_le : LInt_095.lo ≤ (LValRowInterval row095 dxIntList).lo := by
  rw [LInt_095_eq]
theorem LInt_095_hi_ge : (LValRowInterval row095 dxIntList).hi ≤ LInt_095.hi := by
  rw [LInt_095_eq]

def LInt_096 : Interval :=
  { lo := 70101988284773844443743626225461, hi := 70101988284773844443743626225850 }
theorem LInt_096_eq : LValRowInterval row096 dxIntList = LInt_096 := by decide +kernel
theorem LInt_096_lo_le : LInt_096.lo ≤ (LValRowInterval row096 dxIntList).lo := by
  rw [LInt_096_eq]
theorem LInt_096_hi_ge : (LValRowInterval row096 dxIntList).hi ≤ LInt_096.hi := by
  rw [LInt_096_eq]

def LInt_097 : Interval :=
  { lo := 69508010606171612988332485393465, hi := 69508010606171612988332485393862 }
theorem LInt_097_eq : LValRowInterval row097 dxIntList = LInt_097 := by decide +kernel
theorem LInt_097_lo_le : LInt_097.lo ≤ (LValRowInterval row097 dxIntList).lo := by
  rw [LInt_097_eq]
theorem LInt_097_hi_ge : (LValRowInterval row097 dxIntList).hi ≤ LInt_097.hi := by
  rw [LInt_097_eq]

def LInt_098 : Interval :=
  { lo := 68921623942049729746606801813541, hi := 68921623942049729746606801813925 }
theorem LInt_098_eq : LValRowInterval row098 dxIntList = LInt_098 := by decide +kernel
theorem LInt_098_lo_le : LInt_098.lo ≤ (LValRowInterval row098 dxIntList).lo := by
  rw [LInt_098_eq]
theorem LInt_098_hi_ge : (LValRowInterval row098 dxIntList).hi ≤ LInt_098.hi := by
  rw [LInt_098_eq]

def LInt_099 : Interval :=
  { lo := 68342747125885077517420522129844, hi := 68342747125885077517420522130247 }
theorem LInt_099_eq : LValRowInterval row099 dxIntList = LInt_099 := by decide +kernel
theorem LInt_099_lo_le : LInt_099.lo ≤ (LValRowInterval row099 dxIntList).lo := by
  rw [LInt_099_eq]
theorem LInt_099_hi_ge : (LValRowInterval row099 dxIntList).hi ≤ LInt_099.hi := by
  rw [LInt_099_eq]

def LInt_100 : Interval :=
  { lo := 67771308340787294971795354380743, hi := 67771308340787294971795354381136 }
theorem LInt_100_eq : LValRowInterval row100 dxIntList = LInt_100 := by decide +kernel
theorem LInt_100_lo_le : LInt_100.lo ≤ (LValRowInterval row100 dxIntList).lo := by
  rw [LInt_100_eq]
theorem LInt_100_hi_ge : (LValRowInterval row100 dxIntList).hi ≤ LInt_100.hi := by
  rw [LInt_100_eq]

def LInt_101 : Interval :=
  { lo := 67207253292337670612977890853579, hi := 67207253292337670612977890853969 }
theorem LInt_101_eq : LValRowInterval row101 dxIntList = LInt_101 := by decide +kernel
theorem LInt_101_lo_le : LInt_101.lo ≤ (LValRowInterval row101 dxIntList).lo := by
  rw [LInt_101_eq]
theorem LInt_101_hi_ge : (LValRowInterval row101 dxIntList).hi ≤ LInt_101.hi := by
  rw [LInt_101_eq]

def LInt_102 : Interval :=
  { lo := 66650498688195573164568712041892, hi := 66650498688195573164568712042284 }
theorem LInt_102_eq : LValRowInterval row102 dxIntList = LInt_102 := by decide +kernel
theorem LInt_102_lo_le : LInt_102.lo ≤ (LValRowInterval row102 dxIntList).lo := by
  rw [LInt_102_eq]
theorem LInt_102_hi_ge : (LValRowInterval row102 dxIntList).hi ≤ LInt_102.hi := by
  rw [LInt_102_eq]

def LInt_103 : Interval :=
  { lo := 66100962883146408033013100024918, hi := 66100962883146408033013100025295 }
theorem LInt_103_eq : LValRowInterval row103 dxIntList = LInt_103 := by decide +kernel
theorem LInt_103_lo_le : LInt_103.lo ≤ (LValRowInterval row103 dxIntList).lo := by
  rw [LInt_103_eq]
theorem LInt_103_hi_ge : (LValRowInterval row103 dxIntList).hi ≤ LInt_103.hi := by
  rw [LInt_103_eq]

def LInt_104 : Interval :=
  { lo := 65558552090875499919889681635335, hi := 65558552090875499919889681635730 }
theorem LInt_104_eq : LValRowInterval row104 dxIntList = LInt_104 := by decide +kernel
theorem LInt_104_lo_le : LInt_104.lo ≤ (LValRowInterval row104 dxIntList).lo := by
  rw [LInt_104_eq]
theorem LInt_104_hi_ge : (LValRowInterval row104 dxIntList).hi ≤ LInt_104.hi := by
  rw [LInt_104_eq]

def LInt_105 : Interval :=
  { lo := 65023187434855521185199481568258, hi := 65023187434855521185199481568641 }
theorem LInt_105_eq : LValRowInterval row105 dxIntList = LInt_105 := by decide +kernel
theorem LInt_105_lo_le : LInt_105.lo ≤ (LValRowInterval row105 dxIntList).lo := by
  rw [LInt_105_eq]
theorem LInt_105_hi_ge : (LValRowInterval row105 dxIntList).hi ≤ LInt_105.hi := by
  rw [LInt_105_eq]

def LInt_106 : Interval :=
  { lo := 64494785510797466954502523436742, hi := 64494785510797466954502523437127 }
theorem LInt_106_eq : LValRowInterval row106 dxIntList = LInt_106 := by decide +kernel
theorem LInt_106_lo_le : LInt_106.lo ≤ (LValRowInterval row106 dxIntList).lo := by
  rw [LInt_106_eq]
theorem LInt_106_hi_ge : (LValRowInterval row106 dxIntList).hi ≤ LInt_106.hi := by
  rw [LInt_106_eq]

def LInt_107 : Interval :=
  { lo := 63973235969192084710537774347274, hi := 63973235969192084710537774347662 }
theorem LInt_107_eq : LValRowInterval row107 dxIntList = LInt_107 := by decide +kernel
theorem LInt_107_lo_le : LInt_107.lo ≤ (LValRowInterval row107 dxIntList).lo := by
  rw [LInt_107_eq]
theorem LInt_107_hi_ge : (LValRowInterval row107 dxIntList).hi ≤ LInt_107.hi := by
  rw [LInt_107_eq]

def LInt_108 : Interval :=
  { lo := 63458469118022658850331961289075, hi := 63458469118022658850331961289464 }
theorem LInt_108_eq : LValRowInterval row108 dxIntList = LInt_108 := by decide +kernel
theorem LInt_108_lo_le : LInt_108.lo ≤ (LValRowInterval row108 dxIntList).lo := by
  rw [LInt_108_eq]
theorem LInt_108_hi_ge : (LValRowInterval row108 dxIntList).hi ≤ LInt_108.hi := by
  rw [LInt_108_eq]

def LInt_109 : Interval :=
  { lo := 62950367097248485436239705623336, hi := 62950367097248485436239705623730 }
theorem LInt_109_eq : LValRowInterval row109 dxIntList = LInt_109 := by decide +kernel
theorem LInt_109_lo_le : LInt_109.lo ≤ (LValRowInterval row109 dxIntList).lo := by
  rw [LInt_109_eq]
theorem LInt_109_hi_ge : (LValRowInterval row109 dxIntList).hi ≤ LInt_109.hi := by
  rw [LInt_109_eq]

def LInt_110 : Interval :=
  { lo := 62448884379370669723779237983189, hi := 62448884379370669723779237983577 }
theorem LInt_110_eq : LValRowInterval row110 dxIntList = LInt_110 := by decide +kernel
theorem LInt_110_lo_le : LInt_110.lo ≤ (LValRowInterval row110 dxIntList).lo := by
  rw [LInt_110_eq]
theorem LInt_110_hi_ge : (LValRowInterval row110 dxIntList).hi ≤ LInt_110.hi := by
  rw [LInt_110_eq]

def LInt_111 : Interval :=
  { lo := 61953884683517360010142664344028, hi := 61953884683517360010142664344423 }
theorem LInt_111_eq : LValRowInterval row111 dxIntList = LInt_111 := by decide +kernel
theorem LInt_111_lo_le : LInt_111.lo ≤ (LValRowInterval row111 dxIntList).lo := by
  rw [LInt_111_eq]
theorem LInt_111_hi_ge : (LValRowInterval row111 dxIntList).hi ≤ LInt_111.hi := by
  rw [LInt_111_eq]

def LInt_112 : Interval :=
  { lo := 61465300098094128530268146536006, hi := 61465300098094128530268146536383 }
theorem LInt_112_eq : LValRowInterval row112 dxIntList = LInt_112 := by decide +kernel
theorem LInt_112_lo_le : LInt_112.lo ≤ (LValRowInterval row112 dxIntList).lo := by
  rw [LInt_112_eq]
theorem LInt_112_hi_ge : (LValRowInterval row112 dxIntList).hi ≤ LInt_112.hi := by
  rw [LInt_112_eq]

def LInt_113 : Interval :=
  { lo := 60983011270812733223971559923856, hi := 60983011270812733223971559924245 }
theorem LInt_113_eq : LValRowInterval row113 dxIntList = LInt_113 := by decide +kernel
theorem LInt_113_lo_le : LInt_113.lo ≤ (LValRowInterval row113 dxIntList).lo := by
  rw [LInt_113_eq]
theorem LInt_113_hi_ge : (LValRowInterval row113 dxIntList).hi ≤ LInt_113.hi := by
  rw [LInt_113_eq]

def LInt_114 : Interval :=
  { lo := 60506938607361472592630975546221, hi := 60506938607361472592630975546599 }
theorem LInt_114_eq : LValRowInterval row114 dxIntList = LInt_114 := by decide +kernel
theorem LInt_114_lo_le : LInt_114.lo ≤ (LValRowInterval row114 dxIntList).lo := by
  rw [LInt_114_eq]
theorem LInt_114_hi_ge : (LValRowInterval row114 dxIntList).hi ≤ LInt_114.hi := by
  rw [LInt_114_eq]

def LInt_115 : Interval :=
  { lo := 60036994164103276034730038947759, hi := 60036994164103276034730038948142 }
theorem LInt_115_eq : LValRowInterval row115 dxIntList = LInt_115 := by decide +kernel
theorem LInt_115_lo_le : LInt_115.lo ≤ (LValRowInterval row115 dxIntList).lo := by
  rw [LInt_115_eq]
theorem LInt_115_hi_ge : (LValRowInterval row115 dxIntList).hi ≤ LInt_115.hi := by
  rw [LInt_115_eq]

def LInt_116 : Interval :=
  { lo := 59573097290849335717838362953788, hi := 59573097290849335717838362954175 }
theorem LInt_116_eq : LValRowInterval row116 dxIntList = LInt_116 := by decide +kernel
theorem LInt_116_lo_le : LInt_116.lo ≤ (LValRowInterval row116 dxIntList).lo := by
  rw [LInt_116_eq]
theorem LInt_116_hi_ge : (LValRowInterval row116 dxIntList).hi ≤ LInt_116.hi := by
  rw [LInt_116_eq]

def LInt_117 : Interval :=
  { lo := 59115154756338552521077094292379, hi := 59115154756338552521077094292755 }
theorem LInt_117_eq : LValRowInterval row117 dxIntList = LInt_117 := by decide +kernel
theorem LInt_117_lo_le : LInt_117.lo ≤ (LValRowInterval row117 dxIntList).lo := by
  rw [LInt_117_eq]
theorem LInt_117_hi_ge : (LValRowInterval row117 dxIntList).hi ≤ LInt_117.hi := by
  rw [LInt_117_eq]

def LInt_118 : Interval :=
  { lo := 58663088916455668872792646369181, hi := 58663088916455668872792646369565 }
theorem LInt_118_eq : LValRowInterval row118 dxIntList = LInt_118 := by decide +kernel
theorem LInt_118_lo_le : LInt_118.lo ≤ (LValRowInterval row118 dxIntList).lo := by
  rw [LInt_118_eq]
theorem LInt_118_hi_ge : (LValRowInterval row118 dxIntList).hi ≤ LInt_118.hi := by
  rw [LInt_118_eq]

def LInt_119 : Interval :=
  { lo := 58216816960003255137674212394174, hi := 58216816960003255137674212394558 }
theorem LInt_119_eq : LValRowInterval row119 dxIntList = LInt_119 := by decide +kernel
theorem LInt_119_lo_le : LInt_119.lo ≤ (LValRowInterval row119 dxIntList).lo := by
  rw [LInt_119_eq]
theorem LInt_119_hi_ge : (LValRowInterval row119 dxIntList).hi ≤ LInt_119.hi := by
  rw [LInt_119_eq]

def LInt_120 : Interval :=
  { lo := 57776266016318319555813915446306, hi := 57776266016318319555813915446679 }
theorem LInt_120_eq : LValRowInterval row120 dxIntList = LInt_120 := by decide +kernel
theorem LInt_120_lo_le : LInt_120.lo ≤ (LValRowInterval row120 dxIntList).lo := by
  rw [LInt_120_eq]
theorem LInt_120_hi_ge : (LValRowInterval row120 dxIntList).hi ≤ LInt_120.hi := by
  rw [LInt_120_eq]

def LInt_121 : Interval :=
  { lo := 57341364253370582099004345490855, hi := 57341364253370582099004345491239 }
theorem LInt_121_eq : LValRowInterval row121 dxIntList = LInt_121 := by decide +kernel
theorem LInt_121_lo_le : LInt_121.lo ≤ (LValRowInterval row121 dxIntList).lo := by
  rw [LInt_121_eq]
theorem LInt_121_hi_ge : (LValRowInterval row121 dxIntList).hi ≤ LInt_121.hi := by
  rw [LInt_121_eq]

def LInt_122 : Interval :=
  { lo := 56912025737843960516163857501078, hi := 56912025737843960516163857501462 }
theorem LInt_122_eq : LValRowInterval row122 dxIntList = LInt_122 := by decide +kernel
theorem LInt_122_lo_le : LInt_122.lo ≤ (LValRowInterval row122 dxIntList).lo := by
  rw [LInt_122_eq]
theorem LInt_122_hi_ge : (LValRowInterval row122 dxIntList).hi ≤ LInt_122.hi := by
  rw [LInt_122_eq]

def LInt_123 : Interval :=
  { lo := 56488230074745712802088040419449, hi := 56488230074745712802088040419840 }
theorem LInt_123_eq : LValRowInterval row123 dxIntList = LInt_123 := by decide +kernel
theorem LInt_123_lo_le : LInt_123.lo ≤ (LValRowInterval row123 dxIntList).lo := by
  rw [LInt_123_eq]
theorem LInt_123_hi_ge : (LValRowInterval row123 dxIntList).hi ≤ LInt_123.hi := by
  rw [LInt_123_eq]

def LInt_124 : Interval :=
  { lo := 56069902713668886672699811254534, hi := 56069902713668886672699811254908 }
theorem LInt_124_eq : LValRowInterval row124 dxIntList = LInt_124 := by decide +kernel
theorem LInt_124_lo_le : LInt_124.lo ≤ (LValRowInterval row124 dxIntList).lo := by
  rw [LInt_124_eq]
theorem LInt_124_hi_ge : (LValRowInterval row124 dxIntList).hi ≤ LInt_124.hi := by
  rw [LInt_124_eq]

def LInt_125 : Interval :=
  { lo := 55656998546792518200696266686550, hi := 55656998546792518200696266686923 }
theorem LInt_125_eq : LValRowInterval row125 dxIntList = LInt_125 := by decide +kernel
theorem LInt_125_lo_le : LInt_125.lo ≤ (LValRowInterval row125 dxIntList).lo := by
  rw [LInt_125_eq]
theorem LInt_125_hi_ge : (LValRowInterval row125 dxIntList).hi ≤ LInt_125.hi := by
  rw [LInt_125_eq]

def LInt_126 : Interval :=
  { lo := 55249467221467429709739165883893, hi := 55249467221467429709739165884265 }
theorem LInt_126_eq : LValRowInterval row126 dxIntList = LInt_126 := by decide +kernel
theorem LInt_126_lo_le : LInt_126.lo ≤ (LValRowInterval row126 dxIntList).lo := by
  rw [LInt_126_eq]
theorem LInt_126_hi_ge : (LValRowInterval row126 dxIntList).hi ≤ LInt_126.hi := by
  rw [LInt_126_eq]

def LInt_127 : Interval :=
  { lo := 54847269381152309398222597396708, hi := 54847269381152309398222597397082 }
theorem LInt_127_eq : LValRowInterval row127 dxIntList = LInt_127 := by decide +kernel
theorem LInt_127_lo_le : LInt_127.lo ≤ (LValRowInterval row127 dxIntList).lo := by
  rw [LInt_127_eq]
theorem LInt_127_hi_ge : (LValRowInterval row127 dxIntList).hi ≤ LInt_127.hi := by
  rw [LInt_127_eq]

def LInt_128 : Interval :=
  { lo := 54450392413170629199635577515017, hi := 54450392413170629199635577515406 }
theorem LInt_128_eq : LValRowInterval row128 dxIntList = LInt_128 := by decide +kernel
theorem LInt_128_lo_le : LInt_128.lo ≤ (LValRowInterval row128 dxIntList).lo := by
  rw [LInt_128_eq]
theorem LInt_128_hi_ge : (LValRowInterval row128 dxIntList).hi ≤ LInt_128.hi := by
  rw [LInt_128_eq]

def LInt_129 : Interval :=
  { lo := 54058831480776960198718342925763, hi := 54058831480776960198718342926138 }
theorem LInt_129_eq : LValRowInterval row129 dxIntList = LInt_129 := by decide +kernel
theorem LInt_129_lo_le : LInt_129.lo ≤ (LValRowInterval row129 dxIntList).lo := by
  rw [LInt_129_eq]
theorem LInt_129_hi_ge : (LValRowInterval row129 dxIntList).hi ≤ LInt_129.hi := by
  rw [LInt_129_eq]

def LInt_130 : Interval :=
  { lo := 53672586363635615076247726370408, hi := 53672586363635615076247726370794 }
theorem LInt_130_eq : LValRowInterval row130 dxIntList = LInt_130 := by decide +kernel
theorem LInt_130_lo_le : LInt_130.lo ≤ (LValRowInterval row130 dxIntList).lo := by
  rw [LInt_130_eq]
theorem LInt_130_hi_ge : (LValRowInterval row130 dxIntList).hi ≤ LInt_130.hi := by
  rw [LInt_130_eq]

def LInt_131 : Interval :=
  { lo := 53291646761330422418791462633699, hi := 53291646761330422418791462634078 }
theorem LInt_131_eq : LValRowInterval row131 dxIntList = LInt_131 := by decide +kernel
theorem LInt_131_lo_le : LInt_131.lo ≤ (LValRowInterval row131 dxIntList).lo := by
  rw [LInt_131_eq]
theorem LInt_131_hi_ge : (LValRowInterval row131 dxIntList).hi ≤ LInt_131.hi := by
  rw [LInt_131_eq]

def LInt_132 : Interval :=
  { lo := 52916062874334527684541264458997, hi := 52916062874334527684541264459366 }
theorem LInt_132_eq : LValRowInterval row132 dxIntList = LInt_132 := by decide +kernel
theorem LInt_132_lo_le : LInt_132.lo ≤ (LValRowInterval row132 dxIntList).lo := by
  rw [LInt_132_eq]
theorem LInt_132_hi_ge : (LValRowInterval row132 dxIntList).hi ≤ LInt_132.hi := by
  rw [LInt_132_eq]

def LInt_133 : Interval :=
  { lo := 52545867396689471350215717220517, hi := 52545867396689471350215717220904 }
theorem LInt_133_eq : LValRowInterval row133 dxIntList = LInt_133 := by decide +kernel
theorem LInt_133_lo_le : LInt_133.lo ≤ (LValRowInterval row133 dxIntList).lo := by
  rw [LInt_133_eq]
theorem LInt_133_hi_ge : (LValRowInterval row133 dxIntList).hi ≤ LInt_133.hi := by
  rw [LInt_133_eq]

def LInt_134 : Interval :=
  { lo := 52181115994839542287510681349279, hi := 52181115994839542287510681349649 }
theorem LInt_134_eq : LValRowInterval row134 dxIntList = LInt_134 := by decide +kernel
theorem LInt_134_lo_le : LInt_134.lo ≤ (LValRowInterval row134 dxIntList).lo := by
  rw [LInt_134_eq]
theorem LInt_134_hi_ge : (LValRowInterval row134 dxIntList).hi ≤ LInt_134.hi := by
  rw [LInt_134_eq]

def LInt_135 : Interval :=
  { lo := 51821894995910533846882242508452, hi := 51821894995910533846882242508829 }
theorem LInt_135_eq : LValRowInterval row135 dxIntList = LInt_135 := by decide +kernel
theorem LInt_135_lo_le : LInt_135.lo ≤ (LValRowInterval row135 dxIntList).lo := by
  rw [LInt_135_eq]
theorem LInt_135_hi_ge : (LValRowInterval row135 dxIntList).hi ≤ LInt_135.hi := by
  rw [LInt_135_eq]

def LInt_136 : Interval :=
  { lo := 51468301404564627209642029892116, hi := 51468301404564627209642029892493 }
theorem LInt_136_eq : LValRowInterval row136 dxIntList = LInt_136 := by decide +kernel
theorem LInt_136_lo_le : LInt_136.lo ≤ (LValRowInterval row136 dxIntList).lo := by
  rw [LInt_136_eq]
theorem LInt_136_hi_ge : (LValRowInterval row136 dxIntList).hi ≤ LInt_136.hi := by
  rw [LInt_136_eq]

def LInt_137 : Interval :=
  { lo := 51120462322416229026347346546768, hi := 51120462322416229026347346547145 }
theorem LInt_137_eq : LValRowInterval row137 dxIntList = LInt_137 := by decide +kernel
theorem LInt_137_lo_le : LInt_137.lo ≤ (LValRowInterval row137 dxIntList).lo := by
  rw [LInt_137_eq]
theorem LInt_137_hi_ge : (LValRowInterval row137 dxIntList).hi ≤ LInt_137.hi := by
  rw [LInt_137_eq]

def LInt_138 : Interval :=
  { lo := 50778559440641253343283830455112, hi := 50778559440641253343283830455480 }
theorem LInt_138_eq : LValRowInterval row138 dxIntList = LInt_138 := by decide +kernel
theorem LInt_138_lo_le : LInt_138.lo ≤ (LValRowInterval row138 dxIntList).lo := by
  rw [LInt_138_eq]
theorem LInt_138_hi_ge : (LValRowInterval row138 dxIntList).hi ≤ LInt_138.hi := by
  rw [LInt_138_eq]

def LInt_139 : Interval :=
  { lo := 50442742408568948357539372120306, hi := 50442742408568948357539372120678 }
theorem LInt_139_eq : LValRowInterval row139 dxIntList = LInt_139 := by decide +kernel
theorem LInt_139_lo_le : LInt_139.lo ≤ (LValRowInterval row139 dxIntList).lo := by
  rw [LInt_139_eq]
theorem LInt_139_hi_ge : (LValRowInterval row139 dxIntList).hi ≤ LInt_139.hi := by
  rw [LInt_139_eq]

def LInt_140 : Interval :=
  { lo := 50113251360120959379287718313293, hi := 50113251360120959379287718313659 }
theorem LInt_140_eq : LValRowInterval row140 dxIntList = LInt_140 := by decide +kernel
theorem LInt_140_lo_le : LInt_140.lo ≤ (LValRowInterval row140 dxIntList).lo := by
  rw [LInt_140_eq]
theorem LInt_140_hi_ge : (LValRowInterval row140 dxIntList).hi ≤ LInt_140.hi := by
  rw [LInt_140_eq]

def LInt_141 : Interval :=
  { lo := 49790343954059840216883988874089, hi := 49790343954059840216883988874464 }
theorem LInt_141_eq : LValRowInterval row141 dxIntList = LInt_141 := by decide +kernel
theorem LInt_141_lo_le : LInt_141.lo ≤ (LValRowInterval row141 dxIntList).lo := by
  rw [LInt_141_eq]
theorem LInt_141_hi_ge : (LValRowInterval row141 dxIntList).hi ≤ LInt_141.hi := by
  rw [LInt_141_eq]

def LInt_142 : Interval :=
  { lo := 49474358465979778426968233281646, hi := 49474358465979778426968233282013 }
theorem LInt_142_eq : LValRowInterval row142 dxIntList = LInt_142 := by decide +kernel
theorem LInt_142_lo_le : LInt_142.lo ≤ (LValRowInterval row142 dxIntList).lo := by
  rw [LInt_142_eq]
theorem LInt_142_hi_ge : (LValRowInterval row142 dxIntList).hi ≤ LInt_142.hi := by
  rw [LInt_142_eq]

def LInt_143 : Interval :=
  { lo := 49165620910870626197857486063269, hi := 49165620910870626197857486063643 }
theorem LInt_143_eq : LValRowInterval row143 dxIntList = LInt_143 := by decide +kernel
theorem LInt_143_lo_le : LInt_143.lo ≤ (LValRowInterval row143 dxIntList).lo := by
  rw [LInt_143_eq]
theorem LInt_143_hi_ge : (LValRowInterval row143 dxIntList).hi ≤ LInt_143.hi := by
  rw [LInt_143_eq]

def LInt_144 : Interval :=
  { lo := 48864599484857384127347202940152, hi := 48864599484857384127347202940519 }
theorem LInt_144_eq : LValRowInterval row144 dxIntList = LInt_144 := by decide +kernel
theorem LInt_144_lo_le : LInt_144.lo ≤ (LValRowInterval row144 dxIntList).lo := by
  rw [LInt_144_eq]
theorem LInt_144_hi_ge : (LValRowInterval row144 dxIntList).hi ≤ LInt_144.hi := by
  rw [LInt_144_eq]

def LInt_145 : Interval :=
  { lo := 48571760188482797273691789257998, hi := 48571760188482797273691789258372 }
theorem LInt_145_eq : LValRowInterval row145 dxIntList = LInt_145 := by decide +kernel
theorem LInt_145_lo_le : LInt_145.lo ≤ (LValRowInterval row145 dxIntList).lo := by
  rw [LInt_145_eq]
theorem LInt_145_hi_ge : (LValRowInterval row145 dxIntList).hi ≤ LInt_145.hi := by
  rw [LInt_145_eq]

def LInt_146 : Interval :=
  { lo := 48287787933073587340681026860445, hi := 48287787933073587340681026860815 }
theorem LInt_146_eq : LValRowInterval row146 dxIntList = LInt_146 := by decide +kernel
theorem LInt_146_lo_le : LInt_146.lo ≤ (LValRowInterval row146 dxIntList).lo := by
  rw [LInt_146_eq]
theorem LInt_146_hi_ge : (LValRowInterval row146 dxIntList).hi ≤ LInt_146.hi := by
  rw [LInt_146_eq]

def LInt_147 : Interval :=
  { lo := 48013337921561382986348672165155, hi := 48013337921561382986348672165529 }
theorem LInt_147_eq : LValRowInterval row147 dxIntList = LInt_147 := by decide +kernel
theorem LInt_147_lo_le : LInt_147.lo ≤ (LValRowInterval row147 dxIntList).lo := by
  rw [LInt_147_eq]
theorem LInt_147_hi_ge : (LValRowInterval row147 dxIntList).hi ≤ LInt_147.hi := by
  rw [LInt_147_eq]

def LInt_148 : Interval :=
  { lo := 47749328955220352530640889634573, hi := 47749328955220352530640889634937 }
theorem LInt_148_eq : LValRowInterval row148 dxIntList = LInt_148 := by decide +kernel
theorem LInt_148_lo_le : LInt_148.lo ≤ (LValRowInterval row148 dxIntList).lo := by
  rw [LInt_148_eq]
theorem LInt_148_hi_ge : (LValRowInterval row148 dxIntList).hi ≤ LInt_148.hi := by
  rw [LInt_148_eq]

def LInt_149 : Interval :=
  { lo := 47496933139429476137970627826724, hi := 47496933139429476137970627827101 }
theorem LInt_149_eq : LValRowInterval row149 dxIntList = LInt_149 := by decide +kernel
theorem LInt_149_lo_le : LInt_149.lo ≤ (LValRowInterval row149 dxIntList).lo := by
  rw [LInt_149_eq]
theorem LInt_149_hi_ge : (LValRowInterval row149 dxIntList).hi ≤ LInt_149.hi := by
  rw [LInt_149_eq]

def LInt_150 : Interval :=
  { lo := 47257658948924573338420634836714, hi := 47257658948924573338420634837087 }
theorem LInt_150_eq : LValRowInterval row150 dxIntList = LInt_150 := by decide +kernel
theorem LInt_150_lo_le : LInt_150.lo ≤ (LValRowInterval row150 dxIntList).lo := by
  rw [LInt_150_eq]
theorem LInt_150_hi_ge : (LValRowInterval row150 dxIntList).hi ≤ LInt_150.hi := by
  rw [LInt_150_eq]

def LInt_151 : Interval :=
  { lo := 47033475203888018529969227860872, hi := 47033475203888018529969227861238 }
theorem LInt_151_eq : LValRowInterval row151 dxIntList = LInt_151 := by decide +kernel
theorem LInt_151_lo_le : LInt_151.lo ≤ (LValRowInterval row151 dxIntList).lo := by
  rw [LInt_151_eq]
theorem LInt_151_hi_ge : (LValRowInterval row151 dxIntList).hi ≤ LInt_151.hi := by
  rw [LInt_151_eq]

def LInt_152 : Interval :=
  { lo := 46827127365032181253100324940616, hi := 46827127365032181253100324940978 }
theorem LInt_152_eq : LValRowInterval row152 dxIntList = LInt_152 := by decide +kernel
theorem LInt_152_lo_le : LInt_152.lo ≤ (LValRowInterval row152 dxIntList).lo := by
  rw [LInt_152_eq]
theorem LInt_152_hi_ge : (LValRowInterval row152 dxIntList).hi ≤ LInt_152.hi := by
  rw [LInt_152_eq]

def LInt_153 : Interval :=
  { lo := 46641689782015095523874172450740, hi := 46641689782015095523874172451108 }
theorem LInt_153_eq : LValRowInterval row153 dxIntList = LInt_153 := by decide +kernel
theorem LInt_153_lo_le : LInt_153.lo ≤ (LValRowInterval row153 dxIntList).lo := by
  rw [LInt_153_eq]
theorem LInt_153_hi_ge : (LValRowInterval row153 dxIntList).hi ≤ LInt_153.hi := by
  rw [LInt_153_eq]

def LInt_154 : Interval :=
  { lo := 46483596651591190065819869008407, hi := 46483596651591190065819869008764 }
theorem LInt_154_eq : LValRowInterval row154 dxIntList = LInt_154 := by decide +kernel
theorem LInt_154_lo_le : LInt_154.lo ≤ (LValRowInterval row154 dxIntList).lo := by
  rw [LInt_154_eq]
theorem LInt_154_hi_ge : (LValRowInterval row154 dxIntList).hi ≤ LInt_154.hi := by
  rw [LInt_154_eq]

def LInt_155 : Interval :=
  { lo := 46356190324278355929064107705179, hi := 46356190324278355929064107705548 }
theorem LInt_155_eq : LValRowInterval row155 dxIntList = LInt_155 := by decide +kernel
theorem LInt_155_lo_le : LInt_155.lo ≤ (LValRowInterval row155 dxIntList).lo := by
  rw [LInt_155_eq]
theorem LInt_155_hi_ge : (LValRowInterval row155 dxIntList).hi ≤ LInt_155.hi := by
  rw [LInt_155_eq]

def LInt_156 : Interval :=
  { lo := 46263082758539660535557744567445, hi := 46263082758539660535557744567804 }
theorem LInt_156_eq : LValRowInterval row156 dxIntList = LInt_156 := by decide +kernel
theorem LInt_156_lo_le : LInt_156.lo ≤ (LValRowInterval row156 dxIntList).lo := by
  rw [LInt_156_eq]
theorem LInt_156_hi_ge : (LValRowInterval row156 dxIntList).hi ≤ LInt_156.hi := by
  rw [LInt_156_eq]

def LInt_157 : Interval :=
  { lo := 46199802098605259797794857713415, hi := 46199802098605259797794857713772 }
theorem LInt_157_eq : LValRowInterval row157 dxIntList = LInt_157 := by decide +kernel
theorem LInt_157_lo_le : LInt_157.lo ≤ (LValRowInterval row157 dxIntList).lo := by
  rw [LInt_157_eq]
theorem LInt_157_hi_ge : (LValRowInterval row157 dxIntList).hi ≤ LInt_157.hi := by
  rw [LInt_157_eq]

def LInt_158 : Interval :=
  { lo := 46136281265668866017181393408017, hi := 46136281265668866017181393408368 }
theorem LInt_158_eq : LValRowInterval row158 dxIntList = LInt_158 := by decide +kernel
theorem LInt_158_lo_le : LInt_158.lo ≤ (LValRowInterval row158 dxIntList).lo := by
  rw [LInt_158_eq]
theorem LInt_158_hi_ge : (LValRowInterval row158 dxIntList).hi ≤ LInt_158.hi := by
  rw [LInt_158_eq]

def LInt_159 : Interval :=
  { lo := 45974775680200444636334134254835, hi := 45974775680200444636334134255175 }
theorem LInt_159_eq : LValRowInterval row159 dxIntList = LInt_159 := by decide +kernel
theorem LInt_159_lo_le : LInt_159.lo ≤ (LValRowInterval row159 dxIntList).lo := by
  rw [LInt_159_eq]
theorem LInt_159_hi_ge : (LValRowInterval row159 dxIntList).hi ≤ LInt_159.hi := by
  rw [LInt_159_eq]

theorem L_adj_000 : LInt_001.hi ≤ LInt_000.lo := by decide
theorem L_adj_001 : LInt_002.hi ≤ LInt_001.lo := by decide
theorem L_adj_002 : LInt_003.hi ≤ LInt_002.lo := by decide
theorem L_adj_003 : LInt_004.hi ≤ LInt_003.lo := by decide
theorem L_adj_004 : LInt_005.hi ≤ LInt_004.lo := by decide
theorem L_adj_005 : LInt_006.hi ≤ LInt_005.lo := by decide
theorem L_adj_006 : LInt_007.hi ≤ LInt_006.lo := by decide
theorem L_adj_007 : LInt_008.hi ≤ LInt_007.lo := by decide
theorem L_adj_008 : LInt_009.hi ≤ LInt_008.lo := by decide
theorem L_adj_009 : LInt_010.hi ≤ LInt_009.lo := by decide
theorem L_adj_010 : LInt_011.hi ≤ LInt_010.lo := by decide
theorem L_adj_011 : LInt_012.hi ≤ LInt_011.lo := by decide
theorem L_adj_012 : LInt_013.hi ≤ LInt_012.lo := by decide
theorem L_adj_013 : LInt_014.hi ≤ LInt_013.lo := by decide
theorem L_adj_014 : LInt_015.hi ≤ LInt_014.lo := by decide
theorem L_adj_015 : LInt_016.hi ≤ LInt_015.lo := by decide
theorem L_adj_016 : LInt_017.hi ≤ LInt_016.lo := by decide
theorem L_adj_017 : LInt_018.hi ≤ LInt_017.lo := by decide
theorem L_adj_018 : LInt_019.hi ≤ LInt_018.lo := by decide
theorem L_adj_019 : LInt_020.hi ≤ LInt_019.lo := by decide
theorem L_adj_020 : LInt_021.hi ≤ LInt_020.lo := by decide
theorem L_adj_021 : LInt_022.hi ≤ LInt_021.lo := by decide
theorem L_adj_022 : LInt_023.hi ≤ LInt_022.lo := by decide
theorem L_adj_023 : LInt_024.hi ≤ LInt_023.lo := by decide
theorem L_adj_024 : LInt_025.hi ≤ LInt_024.lo := by decide
theorem L_adj_025 : LInt_026.hi ≤ LInt_025.lo := by decide
theorem L_adj_026 : LInt_027.hi ≤ LInt_026.lo := by decide
theorem L_adj_027 : LInt_028.hi ≤ LInt_027.lo := by decide
theorem L_adj_028 : LInt_029.hi ≤ LInt_028.lo := by decide
theorem L_adj_029 : LInt_030.hi ≤ LInt_029.lo := by decide
theorem L_adj_030 : LInt_031.hi ≤ LInt_030.lo := by decide
theorem L_adj_031 : LInt_032.hi ≤ LInt_031.lo := by decide
theorem L_adj_032 : LInt_033.hi ≤ LInt_032.lo := by decide
theorem L_adj_033 : LInt_034.hi ≤ LInt_033.lo := by decide
theorem L_adj_034 : LInt_035.hi ≤ LInt_034.lo := by decide
theorem L_adj_035 : LInt_036.hi ≤ LInt_035.lo := by decide
theorem L_adj_036 : LInt_037.hi ≤ LInt_036.lo := by decide
theorem L_adj_037 : LInt_038.hi ≤ LInt_037.lo := by decide
theorem L_adj_038 : LInt_039.hi ≤ LInt_038.lo := by decide
theorem L_adj_039 : LInt_040.hi ≤ LInt_039.lo := by decide
theorem L_adj_040 : LInt_041.hi ≤ LInt_040.lo := by decide
theorem L_adj_041 : LInt_042.hi ≤ LInt_041.lo := by decide
theorem L_adj_042 : LInt_043.hi ≤ LInt_042.lo := by decide
theorem L_adj_043 : LInt_044.hi ≤ LInt_043.lo := by decide
theorem L_adj_044 : LInt_045.hi ≤ LInt_044.lo := by decide
theorem L_adj_045 : LInt_046.hi ≤ LInt_045.lo := by decide
theorem L_adj_046 : LInt_047.hi ≤ LInt_046.lo := by decide
theorem L_adj_047 : LInt_048.hi ≤ LInt_047.lo := by decide
theorem L_adj_048 : LInt_049.hi ≤ LInt_048.lo := by decide
theorem L_adj_049 : LInt_050.hi ≤ LInt_049.lo := by decide
theorem L_adj_050 : LInt_051.hi ≤ LInt_050.lo := by decide
theorem L_adj_051 : LInt_052.hi ≤ LInt_051.lo := by decide
theorem L_adj_052 : LInt_053.hi ≤ LInt_052.lo := by decide
theorem L_adj_053 : LInt_054.hi ≤ LInt_053.lo := by decide
theorem L_adj_054 : LInt_055.hi ≤ LInt_054.lo := by decide
theorem L_adj_055 : LInt_056.hi ≤ LInt_055.lo := by decide
theorem L_adj_056 : LInt_057.hi ≤ LInt_056.lo := by decide
theorem L_adj_057 : LInt_058.hi ≤ LInt_057.lo := by decide
theorem L_adj_058 : LInt_059.hi ≤ LInt_058.lo := by decide
theorem L_adj_059 : LInt_060.hi ≤ LInt_059.lo := by decide
theorem L_adj_060 : LInt_061.hi ≤ LInt_060.lo := by decide
theorem L_adj_061 : LInt_062.hi ≤ LInt_061.lo := by decide
theorem L_adj_062 : LInt_063.hi ≤ LInt_062.lo := by decide
theorem L_adj_063 : LInt_064.hi ≤ LInt_063.lo := by decide
theorem L_adj_064 : LInt_065.hi ≤ LInt_064.lo := by decide
theorem L_adj_065 : LInt_066.hi ≤ LInt_065.lo := by decide
theorem L_adj_066 : LInt_067.hi ≤ LInt_066.lo := by decide
theorem L_adj_067 : LInt_068.hi ≤ LInt_067.lo := by decide
theorem L_adj_068 : LInt_069.hi ≤ LInt_068.lo := by decide
theorem L_adj_069 : LInt_070.hi ≤ LInt_069.lo := by decide
theorem L_adj_070 : LInt_071.hi ≤ LInt_070.lo := by decide
theorem L_adj_071 : LInt_072.hi ≤ LInt_071.lo := by decide
theorem L_adj_072 : LInt_073.hi ≤ LInt_072.lo := by decide
theorem L_adj_073 : LInt_074.hi ≤ LInt_073.lo := by decide
theorem L_adj_074 : LInt_075.hi ≤ LInt_074.lo := by decide
theorem L_adj_075 : LInt_076.hi ≤ LInt_075.lo := by decide
theorem L_adj_076 : LInt_077.hi ≤ LInt_076.lo := by decide
theorem L_adj_077 : LInt_078.hi ≤ LInt_077.lo := by decide
theorem L_adj_078 : LInt_079.hi ≤ LInt_078.lo := by decide
theorem L_adj_079 : LInt_080.hi ≤ LInt_079.lo := by decide
theorem L_adj_080 : LInt_081.hi ≤ LInt_080.lo := by decide
theorem L_adj_081 : LInt_082.hi ≤ LInt_081.lo := by decide
theorem L_adj_082 : LInt_083.hi ≤ LInt_082.lo := by decide
theorem L_adj_083 : LInt_084.hi ≤ LInt_083.lo := by decide
theorem L_adj_084 : LInt_085.hi ≤ LInt_084.lo := by decide
theorem L_adj_085 : LInt_086.hi ≤ LInt_085.lo := by decide
theorem L_adj_086 : LInt_087.hi ≤ LInt_086.lo := by decide
theorem L_adj_087 : LInt_088.hi ≤ LInt_087.lo := by decide
theorem L_adj_088 : LInt_089.hi ≤ LInt_088.lo := by decide
theorem L_adj_089 : LInt_090.hi ≤ LInt_089.lo := by decide
theorem L_adj_090 : LInt_091.hi ≤ LInt_090.lo := by decide
theorem L_adj_091 : LInt_092.hi ≤ LInt_091.lo := by decide
theorem L_adj_092 : LInt_093.hi ≤ LInt_092.lo := by decide
theorem L_adj_093 : LInt_094.hi ≤ LInt_093.lo := by decide
theorem L_adj_094 : LInt_095.hi ≤ LInt_094.lo := by decide
theorem L_adj_095 : LInt_096.hi ≤ LInt_095.lo := by decide
theorem L_adj_096 : LInt_097.hi ≤ LInt_096.lo := by decide
theorem L_adj_097 : LInt_098.hi ≤ LInt_097.lo := by decide
theorem L_adj_098 : LInt_099.hi ≤ LInt_098.lo := by decide
theorem L_adj_099 : LInt_100.hi ≤ LInt_099.lo := by decide
theorem L_adj_100 : LInt_101.hi ≤ LInt_100.lo := by decide
theorem L_adj_101 : LInt_102.hi ≤ LInt_101.lo := by decide
theorem L_adj_102 : LInt_103.hi ≤ LInt_102.lo := by decide
theorem L_adj_103 : LInt_104.hi ≤ LInt_103.lo := by decide
theorem L_adj_104 : LInt_105.hi ≤ LInt_104.lo := by decide
theorem L_adj_105 : LInt_106.hi ≤ LInt_105.lo := by decide
theorem L_adj_106 : LInt_107.hi ≤ LInt_106.lo := by decide
theorem L_adj_107 : LInt_108.hi ≤ LInt_107.lo := by decide
theorem L_adj_108 : LInt_109.hi ≤ LInt_108.lo := by decide
theorem L_adj_109 : LInt_110.hi ≤ LInt_109.lo := by decide
theorem L_adj_110 : LInt_111.hi ≤ LInt_110.lo := by decide
theorem L_adj_111 : LInt_112.hi ≤ LInt_111.lo := by decide
theorem L_adj_112 : LInt_113.hi ≤ LInt_112.lo := by decide
theorem L_adj_113 : LInt_114.hi ≤ LInt_113.lo := by decide
theorem L_adj_114 : LInt_115.hi ≤ LInt_114.lo := by decide
theorem L_adj_115 : LInt_116.hi ≤ LInt_115.lo := by decide
theorem L_adj_116 : LInt_117.hi ≤ LInt_116.lo := by decide
theorem L_adj_117 : LInt_118.hi ≤ LInt_117.lo := by decide
theorem L_adj_118 : LInt_119.hi ≤ LInt_118.lo := by decide
theorem L_adj_119 : LInt_120.hi ≤ LInt_119.lo := by decide
theorem L_adj_120 : LInt_121.hi ≤ LInt_120.lo := by decide
theorem L_adj_121 : LInt_122.hi ≤ LInt_121.lo := by decide
theorem L_adj_122 : LInt_123.hi ≤ LInt_122.lo := by decide
theorem L_adj_123 : LInt_124.hi ≤ LInt_123.lo := by decide
theorem L_adj_124 : LInt_125.hi ≤ LInt_124.lo := by decide
theorem L_adj_125 : LInt_126.hi ≤ LInt_125.lo := by decide
theorem L_adj_126 : LInt_127.hi ≤ LInt_126.lo := by decide
theorem L_adj_127 : LInt_128.hi ≤ LInt_127.lo := by decide
theorem L_adj_128 : LInt_129.hi ≤ LInt_128.lo := by decide
theorem L_adj_129 : LInt_130.hi ≤ LInt_129.lo := by decide
theorem L_adj_130 : LInt_131.hi ≤ LInt_130.lo := by decide
theorem L_adj_131 : LInt_132.hi ≤ LInt_131.lo := by decide
theorem L_adj_132 : LInt_133.hi ≤ LInt_132.lo := by decide
theorem L_adj_133 : LInt_134.hi ≤ LInt_133.lo := by decide
theorem L_adj_134 : LInt_135.hi ≤ LInt_134.lo := by decide
theorem L_adj_135 : LInt_136.hi ≤ LInt_135.lo := by decide
theorem L_adj_136 : LInt_137.hi ≤ LInt_136.lo := by decide
theorem L_adj_137 : LInt_138.hi ≤ LInt_137.lo := by decide
theorem L_adj_138 : LInt_139.hi ≤ LInt_138.lo := by decide
theorem L_adj_139 : LInt_140.hi ≤ LInt_139.lo := by decide
theorem L_adj_140 : LInt_141.hi ≤ LInt_140.lo := by decide
theorem L_adj_141 : LInt_142.hi ≤ LInt_141.lo := by decide
theorem L_adj_142 : LInt_143.hi ≤ LInt_142.lo := by decide
theorem L_adj_143 : LInt_144.hi ≤ LInt_143.lo := by decide
theorem L_adj_144 : LInt_145.hi ≤ LInt_144.lo := by decide
theorem L_adj_145 : LInt_146.hi ≤ LInt_145.lo := by decide
theorem L_adj_146 : LInt_147.hi ≤ LInt_146.lo := by decide
theorem L_adj_147 : LInt_148.hi ≤ LInt_147.lo := by decide
theorem L_adj_148 : LInt_149.hi ≤ LInt_148.lo := by decide
theorem L_adj_149 : LInt_150.hi ≤ LInt_149.lo := by decide
theorem L_adj_150 : LInt_151.hi ≤ LInt_150.lo := by decide
theorem L_adj_151 : LInt_152.hi ≤ LInt_151.lo := by decide
theorem L_adj_152 : LInt_153.hi ≤ LInt_152.lo := by decide
theorem L_adj_153 : LInt_154.hi ≤ LInt_153.lo := by decide
theorem L_adj_154 : LInt_155.hi ≤ LInt_154.lo := by decide
theorem L_adj_155 : LInt_156.hi ≤ LInt_155.lo := by decide
theorem L_adj_156 : LInt_157.hi ≤ LInt_156.lo := by decide
theorem L_adj_157 : LInt_158.hi ≤ LInt_157.lo := by decide
theorem L_adj_158 : LInt_159.hi ≤ LInt_158.lo := by decide

end KomlosConjecture.Numeric.Cert.LVal
